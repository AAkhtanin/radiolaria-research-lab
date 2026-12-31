"""Tests interface and mathematical controls in fresh temporary directories."""
from pathlib import Path
import json
from copy import deepcopy
from tempfile import TemporaryDirectory
import subprocess
import sys

base=Path(__file__).resolve().parent
raw=(base/'solution'/'candidate.json').read_bytes()
a=json.loads(raw)['answer']
def encode(obj):
    return json.dumps(obj).encode()
def edit(**updates):
    return encode({'answer': dict(a,**updates)})
def row(i,r):
    rows=deepcopy(a['rows'])
    rows[i]=r
    return edit(rows=rows)

def try_case(name,b,score,argv=()):
    with TemporaryDirectory() as d:
        p=Path(d)
        (p/'verify.py').write_bytes((base/'verify.py').read_bytes())
        if b is not None:
            (p/'candidate.json').write_bytes(b)
        cp=subprocess.run([sys.executable,'-ISB','verify.py',*argv],cwd=d,
                          capture_output=True, text=True, check=True,timeout=10)
        out=json.loads(cp.stdout)
        if cp.stderr or type(out.get('score')) is not int or out['score']!=score:
            raise RuntimeError((name,out,cp.stderr))
        print(name,score,out['feedback'])

try_case('reference',raw,1)
try_case('relabelled',edit(labels=[7-n for n in a['labels']],extra=[7,2]),1)
try_case('reverse row order',edit(rows=a['rows'][::-1],labels=a['labels'][::-1],
                                  flip=5,extra=[5,0]),1)
try_case('missing',None,0)
try_case('malformed',b'[',0)
try_case('duplicate',b'{"answer":{},'+raw[1:],0)
try_case('extra outer field',encode({'answer':a,'other':1}),0)
try_case('extra inner field',edit(other=0),0)
try_case('nonfinite',edit(flip=float('nan')),0)
try_case('float',edit(flip=2.0),0)
try_case('boolean',edit(flip=True),0)
try_case('empty',encode({'answer':{}}),0)
try_case('bad encoding',b'\xff',0)
try_case('arguments',raw,0,('extra',))
try_case('too large',raw+b' '*4096,0)
try_case('out of range',edit(flip=8),0)
try_case('duplicate row',row(2,a['rows'][1]),0)
try_case('wrong pair',edit(extra=[0,3]),0)
try_case('identity partition',edit(labels=list(range(8))),0)
try_case('broken premise',edit(labels=[0]*8),0)
try_case('flip breaks overlap',edit(flip=4),0)
try_case('flip duplicates a row',edit(flip=6),0)
try_case('flip disconnects a fibre',edit(flip=3),0)
try_case('all coarse checks pass, obstruction remains',
         edit(rows=[[0,0,0],[0,0,1],[0,0,2],[0,1,0],[1,0,1],[1,1,1],[2,1,0],[2,1,1]],
              labels=[0,1,2,3,1,5,3,7],flip=2,extra=[5,7]),0)
print('PASS')
