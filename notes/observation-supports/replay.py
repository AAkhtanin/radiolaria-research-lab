"""Run all offline Python checks from any working directory."""
from pathlib import Path
import subprocess,sys
root=Path(__file__).resolve().parent
runs=[('check.py','results.txt'),('tariff.py','tariff-results.txt'),
      ('crosscheck.py',None),('verify_three.py',None),
      ('cycle_check.py','cycle-results.txt'),('edit_census.py','edit-results.txt'),
      ('least.py','least-results.txt'),('task/quality_check.py','task/QC.txt'),
      ('bridge.py','bridge-results.txt'),('choices.py','choices-results.txt'),('orbit.py','orbit-results.txt'),
      ('range_check.py','range-results.txt'),('overlap_check.py','overlap-results.txt'),
      ('faces_check.py','faces-results.txt'),
      ('dual_check.py','dual-results.txt'),('repair_check.py','repair-results.txt'),
      ('select_pair.py','select-pair-results.txt')]
for src,out in runs:
    got=subprocess.check_output([sys.executable,'-ISB',str(root/src)],cwd=root,timeout=180)
    if out and got.decode().splitlines()!=(root/out).read_text(encoding='utf-8').splitlines():
        raise SystemExit("Output mismatch for "+src)
    print(src,'PASS',flush=True)
