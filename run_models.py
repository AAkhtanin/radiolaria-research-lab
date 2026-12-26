"""Run six larger models from a trusted, freshly prepared case workspace."""
import argparse
import json
import os
from pathlib import Path
import re
import runpy
import shutil
import subprocess

ROOT = Path(__file__).resolve().parent
EXAMPLE = ROOT / 'examples' / 'case'
driver = runpy.run_path(str(EXAMPLE / 'reproduce.py'))
inventory, digest, require = (driver[k] for k in ('inventory', 'digest', 'require'))
MODELS = ('P1', 'P2', 'P3', 'P4', 'R4', 'R5')


def run(case, fresh, image, models):
    source = case / 'stage'
    report = json.loads((case / 'logs/report.json').read_bytes())
    expected = json.loads((EXAMPLE / 'evidence/report.json').read_bytes())
    for field in ('revision', 'tree', 'inputs', 'driver', 'compiler', 'result'):
        require(report[field] == expected[field], field)
    require(not fresh.exists() and fresh.parent.is_dir(), 'provide a new output path')
    require(not fresh.is_relative_to(case) and not fresh.is_relative_to(ROOT), 'separate paths')
    require(not image or re.fullmatch(r'sha256:[0-9a-f]{64}', image), 'local image ID')
    fresh.mkdir(mode=0o700)
    base = fresh / 'stage'
    shutil.copytree(source, base, symlinks=True,
                    ignore=lambda parent, files: ['target', 'out'] if Path(parent) == source else [])
    files = inventory(base)
    require(files.pop('rattle')[1] == report['compiler'], 'compiler changed')
    common = {k: files.pop(k) for k in list(files) if k.startswith(('core.', 'logic.checked/'))}
    require(digest(files) == report['inputs'], 'staged source mismatch')
    common.update(inventory(case / 'common'))
    require(digest(common) == report['phases']['common']['outputs'], 'common inventory')
    if image:
        (base / 'out').mkdir()
        (base / 'target').mkdir()
    for model in models:
        lib = 'radik_' + model.lower()
        phases = {}
        for phase in ('A', 'B', 'A2'):
            src = ROOT / 'models' / model / 'series' / phase
            bad = phase == 'B'
            result = fresh / model / phase
            result.mkdir(parents=True)
            # Bind each phase directly to its destination, without moving a Docker mount.
            target = (result if image else base) / 'target'
            out = (result if image else base) / 'out'
            out.mkdir()
            shutil.copytree(src / 'target', target)
            record = json.loads((src / 'record.json').read_bytes())
            require(inventory(target) == record['target'], 'model inputs')
            prefix = []
            if image:
                prefix = ['docker', 'run', '--rm', '--pull=never', '--network=none',
                          '--read-only', '--memory=6g', '--cpus=5', '--cap-drop=ALL',
                          '--security-opt=no-new-privileges', '--user', f'{os.getuid()}:{os.getgid()}',
                          '--tmpfs', '/tmp:rw,nosuid,nodev,size=256m', '-w', '/lab',
                          '-v', f'{base}:/lab:ro', '-v', f'{target}:/lab/target:ro', '-v', f'{out}:/lab/out:rw', image]
            calls = []
            for step, args in driver['arguments'](base, phase):
                cmd = [s.replace('radik_r5', lib) for s in args]
                task = subprocess.run(prefix + cmd, cwd=base, stdin=subprocess.DEVNULL,
                                      capture_output=True)
                for name in ('stdout', 'stderr'):
                    (result / (step + '.' + name)).write_bytes(getattr(task, name))
                calls.append({'argv': cmd, 'exit': task.returncode})
                print(model, phase, step, task.returncode, flush=True)
                if bad and step == 'theorem':
                    require(task.returncode == 1, 'expected theorem refusal')
                    require(task.stderr.count(b'error: ') == 1 and b'found 1 error' in task.stderr,
                            'unexpected diagnostic')
                    break
                require(task.returncode == 0, 'unexpected compiler failure')
            require(inventory(target) == record['target'], 'model input changed')
            if not image:
                target.rename(result / 'target')
                out.rename(result / 'out')
            phases[phase] = {'calls': calls, 'outputs': inventory(result / 'out')}
        require(phases['A']['outputs'] == phases['A2']['outputs'], 'restored outputs differ')
        driver['emit'](fresh / model / 'calls.json', phases)
    print('Compiler runs complete. Check the specific refusals with verify.py --models.')


if __name__ == '__main__':
    os.umask(0o077)
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('case', type=Path)
    parser.add_argument('fresh', type=Path)
    parser.add_argument('--docker')
    parser.add_argument('--only', nargs='+', choices=MODELS, default=MODELS)
    args = parser.parse_args()
    run(args.case.resolve(), args.fresh.resolve(), args.docker, args.only)
