"""Offline evidence reader for Radiolaria Research Lab. Requires Python 3.11+."""
import argparse
import base64
import difflib
import hashlib
import json
from pathlib import Path
import runpy
import subprocess
import sys
import unicodedata
import re

ROOT = Path(__file__).resolve().parent
PHASES = ('A', 'B', 'A2')
# library, exported answers, functions, failed caller, condition, refusal layer
CASES = {
    'case': ('radik_r5', 8, 2, 'assign', 'attribution', 'answers'),
    'attempt': ('radik_keep', 9, 4, 'replay', 'origin', 'answers'),
    'P1': ('radik_p1', 75, 9, 'same_body_replay', 'capacity', 'answers'),
    'P2': ('radik_p2', 13, 2, 'reopen', 'silent', 'proofs'),
    'P3': ('radik_p3', 41, 5, 'validate_reply', 'binding', 'answers'),
    'P4': ('radik_p4', 84, 6, 'read_status', 'command', 'answers'),
    'R4': ('radik_r4', 113, 33, 'receive', 'durable', 'answers'),
    'R5': ('radik_r5', 132, 37, 'assign', 'attribution', 'answers'),
}


def need(value, context):
    if not value:
        raise ValueError(context)


def unique(pairs):
    obj = dict(pairs)
    need(len(obj) == len(pairs), 'duplicate JSON field')
    return obj


def read(path):
    return json.loads(path.read_bytes(), object_pairs_hook=unique)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def hashed(path):
    with path.open('rb') as f:
        return hashlib.file_digest(f, 'sha256').hexdigest()


def canonical(obj):
    return sha((json.dumps(obj, sort_keys=True, separators=(',', ':')) + '\n').encode())


def pair(path):
    return [path.stat().st_size, hashed(path)]


def inventory(path):
    return {p.relative_to(path).as_posix(): pair(p) for p in path.rglob('*') if p.is_file()}


def object_bytes(path):
    data = path.read_bytes()
    if path.suffix == '.b64':
        raw = base64.b64decode(data.replace(b'\n', b''), validate=True)
        need(data == base64.encodebytes(raw), 'noncanonical object')
        return raw
    return data


def object_pair(path):
    raw = object_bytes(path)
    return [len(raw), sha(raw)]


def check_text(text, context):
    # Preserve mathematical notation. Check literal text and Unicode escapes in source and data.
    normalized = re.sub(r'\\u([0-9a-fA-F]{4})', lambda m: chr(int(m[1], 16)), text)
    need(all('CYRILLIC' not in unicodedata.name(c, '') for c in set(normalized) if ord(c) > 127),
         'unexpected script in ' + str(context))


# These four published notes are binary. The release inventory covers every byte.
PDF_NOTES = {
    'notes/observation-supports/Four-geometries.pdf',
    'notes/observation-supports/Observation-supports.pdf',
    'notes/observation-supports/Three-lines.pdf',
    'notes/observation-supports/Two-checks.pdf',
}


def release():
    stored = {}
    for row in (ROOT / 'SHA256SUMS').read_text().splitlines():
        h, p = row.split('  ', 1)
        need(p not in stored, 'duplicate path')
        stored[p] = h
    actual = {}
    for p in ROOT.rglob('*'):
        rel = p.relative_to(ROOT)
        if rel.parts[0] == '.git':
            continue
        need(not p.is_symlink(), f'unexpected link {rel}')
        check_text(rel.as_posix(), 'path')
        if p.is_file():
            if rel.as_posix() in PDF_NOTES:
                need(p.read_bytes().startswith(b'%PDF-'), f'invalid PDF header {rel}')
            else:
                check_text(p.read_text(encoding='utf-8'), rel)
        if p.is_file() and rel.as_posix() != 'SHA256SUMS':
            actual[rel.as_posix()] = hashed(p)
    need(actual == stored, 'file list or hash mismatch, use a clean checkout')
    print(f'Inventory verified · {len(actual)} files plus SHA256SUMS')


def markers(data, module):
    head, sep, body = data.partition(b'\n--@ body ')
    need(sep and body and head.splitlines()[0] == b'--@ antt-checked 98', module)
    tags = {}
    for line in head.splitlines():
        if line.startswith(b'--@ '):
            key, _, value = line[4:].partition(b' ')
            if key in (b'module', b'interface', b'refused', b'skipped'):
                need(key not in tags, 'duplicate header field')
                tags[key] = value if key == b'module' else json.loads(value, object_pairs_hook=unique)
    need(tags[b'module'] == module.encode(), 'unexpected module ' + module)
    interface = tags[b'interface']
    refused = tags.get(b'refused', [])
    skipped = {s['name']: [m[1] for m in s['mentions']] for s in tags.get(b'skipped', [])}
    need(len(skipped) == len(tags.get(b'skipped', [])), 'duplicate skipped marker')
    names = set()
    for x in interface['exports']:
        entry = interface['globals'][x['global']]
        name = x['spelling']
        need(name == entry['name'] and name not in names and entry['axiom'] is False, 'export ' + name)
        names.add(name)
        if name in refused or name in skipped:
            need(entry['kernel'] == {'unadmitted': True}, 'unadmitted marker')
        elif module.endswith('-proofs') and name == 'module.@generated':
            need(set(entry['kernel']) == {'def'}, 'generated definition')
        else:
            need(entry['kernel'] == {'sealed': module + '.' + name}, 'seal ' + name)
    need(set(refused).isdisjoint(skipped) and (set(refused) | set(skipped)) <= names, 'unknown marker')
    return names, refused, skipped


def inspect(name, phase, files):
    lib, goals, functions, caller, condition, layer = CASES[name]
    bad = phase == 'B'
    fail = caller + '-returns-clause-' + condition
    families = {'answers': goals, 'theorems': functions, 'link': 1}
    if name not in ('case', 'attempt'):
        families['proofs'] = 7 if name == 'P2' else 1
    expected = set(families)
    if name == 'R5':
        expected.update("answers.piece'" + str(i) for i in range(4))
    need(set(files) == expected, 'incorrect module set ' + name)
    for k, count in families.items():
        exports, refused, skipped = set(), [], {}
        for key, f in files.items():
            if key.split('.')[0] != k:
                continue
            found, missing, blocked = markers(object_bytes(f), f'Rattle-{lib}-crate-{key}')
            need(not exports.intersection(found), 'overlapping answers')
            exports.update(found)
            refused.extend(missing)
            skipped.update(blocked)
        need(len(exports) == count, f'{name} {phase} {k} count')
        need(refused == ([fail] if k == layer and bad else []), f'{name} {phase} {k} refusal')
        expect = {'theorems': {caller: [fail]}, 'link': {'theorem': ['proofs']}}
        need(skipped == (expect.get(k, {}) if bad else {}), f'{name} {phase} {k} skipped')
    return goals - int(bad and layer == 'answers')


def check_calls(steps, phase):
    want = [('contracts', 0), ('theorem', 1 if phase == 'B' else 0)]
    if phase != 'B':
        want.append(('typing', 0))
    need([(c['step'] if 'step' in c else c['argv'][1], c['exit']) for c in steps] == want, 'call order')


def diagnostic(name, text):
    _, _, _, caller, condition, layer = CASES[name]
    need(text.count('error: ') == 1 and text.count('found 1 error') == 1, name + ' error count')
    if layer == 'proofs':
        need('reopen-returns-clause-silent' in text and 'Path ℕ 1 0' in text and 'Path ℕ 1 1' in text,
             'P2 diagnostic')
    else:
        need(f'error: `{caller}`' in text and text.count('goal returns-clause-') == 1 and
             'goal returns-clause-' + condition in text, name + ' diagnostic')


def check_example(name, fresh=None):
    folder = ROOT / 'examples' / name
    ev = folder / 'evidence'
    reference = read(ev / 'report.json')
    lib = CASES[name][0]
    driver = runpy.run_path(str(folder / 'reproduce.py'))
    target = folder / ('minimal' if name == 'case' else 'target')
    need(hashed(folder / 'reproduce.py') == reference['driver'], 'driver')
    need(reference['revision'] == driver['REVISION'] and reference['tree'] == driver['TREE'], 'revision')
    original = inventory(target)
    need(canonical(original) == reference['minimal'] == driver['TARGET'], 'target')
    changed = driver['patched']((target / 'src/lib.rt').read_bytes())
    mutated = dict(original, **{'src/lib.rt': [len(changed), sha(changed)]})
    need(mutated != original, 'inactive patch')
    report = read(fresh / 'logs/report.json') if fresh else reference
    for field in ('revision', 'tree', 'driver', 'inputs', 'minimal', 'compiler', 'result'):
        need(report[field] == reference[field], field)
    need(report['phases']['common']['outputs'] == reference['phases']['common']['outputs'], 'common inventory')
    common = report['phases']['common']['calls']
    need([(c['argv'][1], c['exit']) for c in common] ==
         [('logic', 0), ('interface', 0), ('contracts', 0)], 'common preparation')
    results = []
    for phase in PHASES:
        info = report['phases'][phase]
        check_calls(info['calls'], phase)
        need(info['target'] == (mutated if phase == 'B' else original), 'example target')
        outputs = read(ev / phase / 'inventory.json')
        need(len(outputs) == info['count'] and canonical(outputs) == info['outputs'], 'output list')
        if fresh:
            need(inventory(fresh / phase) == outputs, 'fresh output differs from record')
        selected = {}
        for key in ('answers', 'theorems', 'link'):
            obj = f'{lib}.theorem.cache/Rattle-{lib}-crate-{key}.oantt'
            path = fresh / phase / obj if fresh else ev / phase / (key + '.oantt.b64')
            need(object_pair(path) == outputs[obj], 'example output ' + key)
            selected[key] = path
        results.append(inspect(name, phase, selected))
    stderr = fresh / 'logs/B-theorem.stderr' if fresh else ev / 'B-theorem.stderr'
    need(hashed(stderr) == report['phases']['B']['calls'][1]['stderr'] ==
         reference['phases']['B']['calls'][1]['stderr'], 'diagnostic hash')
    diagnostic(name, stderr.read_text())
    need(inventory(ev / 'A') == inventory(ev / 'A2'), 'example restoration')
    return results


def check_model(name, fresh=None):
    root = ROOT / 'models' / name
    lib = CASES[name][0]
    calls = read(fresh / 'calls.json') if fresh else None
    results, all_files, inputs = [], [], []
    for phase in PHASES:
        src = root / 'series' / phase
        record = read(src / 'record.json')
        need((record['library'], record['phase']) == (lib, phase), 'model binding')
        check_calls(record['steps'], phase)
        need(inventory(src / 'target') == record['target'], 'model target')
        inputs.append(record['target'])
        selected = {}
        for obj in (src / 'headers').glob('*.oantt.b64'):
            need(object_pair(obj) == record['theorem_cache'][obj.stem], 'evidence object ' + obj.stem)
            key = Path(obj.stem).stem.removeprefix(f'Rattle-{lib}-crate-')
            selected[key] = obj
        if fresh:
            live = fresh / phase
            check_calls(calls[phase]['calls'], phase)
            need(inventory(live / 'target') == record['target'], 'fresh target')
            need(inventory(live / 'out') == calls[phase]['outputs'], 'fresh inventory')
            cache = live / 'out' / (lib + '.theorem.cache')
            need(inventory(cache) == record['theorem_cache'], 'original theorem cache differs ' + name + phase)
            selected = {key: cache / p.stem for key, p in selected.items()}
        if phase == 'B':
            need(hashed(src / 'theorem.stderr') == record['steps'][1]['log'], 'diagnostic')
            expected = (src / 'theorem.stderr').read_bytes()
            if fresh:
                if name == 'P2':
                    expected = expected.replace(b'tests/programs/radik_p2/proofs/Lib.antt:27:34',
                                                b'target/proofs/Lib.antt:27:34', 1)
                need((live / 'theorem.stderr').read_bytes() == expected, 'changed diagnostic ' + name)
            diagnostic(name, expected.decode())
        results.append(inspect(name, phase, selected))
        all_files.append({k: sha(object_bytes(p)) for k, p in selected.items()})
    need(inputs[0] == inputs[2] and all_files[0] == all_files[2], name + ' restoration')
    need([k for k in inputs[0] if inputs[0][k] != inputs[1][k]] == ['src/lib.rt'], 'unexpected mutation')
    if fresh:
        need(calls['A']['outputs'] == calls['A2']['outputs'], 'fresh restoration')
    a, b = [(root / 'series' / p / 'target/src/lib.rt').read_bytes().splitlines(True) for p in ('A','B')]
    diff = b''.join(difflib.diff_bytes(difflib.unified_diff, a, b, fromfile=b'a/src/lib.rt', tofile=b'b/src/lib.rt'))
    need(diff == (root / 'intentional-error.patch').read_bytes(), 'model patch')
    return results


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--examples', type=Path, help='parent of fresh case and attempt directories')
    cli.add_argument('--models', type=Path, help='fresh run_models.py output')
    cli.add_argument('--only', choices=list(CASES)[2:], nargs='+', help='subset of fresh models')
    args = cli.parse_args()
    need(not args.only or args.models, '--only requires --models')
    release()
    for name, (_, _, _, caller, clause, layer) in CASES.items():
        small = name in ('case', 'attempt')
        fn = check_example if small else check_model
        results = fn(name)
        print(f'{name:7} answers {results} · B {layer} → {caller}-returns-clause-{clause}')
        fresh = args.examples if small else args.models
        if fresh and (small or not args.only or name in args.only):
            need(fn(name, fresh / name) == results, 'fresh markers')
            print(f'{name:7} fresh run checked')
    for path in ('P1/refinement/verify.py', 'P1/refinement/bridge.py', 'P3/model/controls.py',
                 'P4/model/fields.py', 'R5/joint/verify.py'):
        child = subprocess.run([sys.executable, '-ISB', ROOT / 'models' / path],
                               cwd=ROOT, capture_output=True, text=True, check=True)
        json.loads(child.stdout)
        print('Passed', path)


if __name__ == '__main__':
    main()
