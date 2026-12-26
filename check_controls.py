"""Exercise the offline reader against six isolated changes to copies of its inputs."""
from pathlib import Path
from tempfile import TemporaryDirectory
import shutil
import runpy

ROOT = Path(__file__).resolve().parent
v = runpy.run_path(str(ROOT / 'verify.py'))
model = v['check_model']
example = v['check_example']


def test(root, label, path, change, run, expected):
    file = root / path
    original = file.read_bytes()
    changed = change(original)
    if original == changed:
        raise ValueError('inactive control ' + label)
    file.write_bytes(changed)
    try:
        run()
    except ValueError as exc:
        if str(exc) != expected:
            raise
        print('Rejected', label)
    else:
        raise ValueError('accepted ' + label)
    finally:
        file.write_bytes(original)
    run()


def controls():
    with TemporaryDirectory() as scratch:
        root = Path(scratch) / 'reader'
        for folder in ('models', 'examples'):
            shutil.copytree(ROOT / folder, root / folder)
        # Run the content checks directly without relying on the top-level checksum list.
        model.__globals__['ROOT'] = root
        test(root, 'wrong case', 'examples/case/evidence/B/answers.oantt.b64',
             lambda b: (root / 'examples/case/evidence/A/answers.oantt.b64').read_bytes(),
             lambda: example('case'), 'example output answers')
        test(root, 'wrong diagnostic', 'examples/attempt/evidence/B-theorem.stderr',
             lambda b: b.replace(b'origin', b'wrong'), lambda: example('attempt'), 'diagnostic hash')
        test(root, 'changed restoration', 'models/P1/series/A2/target/src/lib.rt',
             lambda b: b + b' ', lambda: model('P1'), 'model target')
        test(root, 'other proof result', 'models/P2/series/B/headers/Rattle-radik_p2-crate-proofs.oantt.b64',
             lambda b: (root / 'models/P2/series/A/headers/Rattle-radik_p2-crate-proofs.oantt.b64').read_bytes(),
             lambda: model('P2'), 'evidence object Rattle-radik_p2-crate-proofs.oantt')
        test(root, 'wrong change description', 'models/R4/intentional-error.patch',
             lambda b: b + b' ', lambda: model('R4'), 'model patch')
        test(root, 'wrong phase', 'models/R5/series/B/record.json',
             lambda b: b.replace(b'"phase": "B"', b'"phase": "A"'), lambda: model('R5'), 'model binding')
        print('All six originals accepted again')


if __name__ == '__main__':
    controls()
