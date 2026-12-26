from pathlib import Path
import sys,hashlib
here=Path(__file__).resolve().parent
root=here.parent
sys.path.insert(0,str(here))
from explore import Graph
from survey import *
from inputs import local_laws
from controls import controls,pressure
from scenarios import evidence
def build():
    for line in (here/'PRIOR.txt').read_text().splitlines():
        digest,name=line.split('  ')
        need(hashlib.sha256((root/name).read_bytes()).hexdigest()==digest,'input')
    ref=json.loads((root/'r4/history/certificate.json').read_bytes())['profiles']
    prior=json.loads((root/'decision/TWO_CASES.json').read_bytes())
    graphs={p:Graph(p,ref[p]) for p in ('single','duplicate','ordinal')}
    masks={p:isolated(g) for p,g in graphs.items()}
    return dict(scenarios={p:evidence(g) for p,g in graphs.items()},controls=controls(graphs),reserve=pressure(graphs),decisions={p:local_laws(g) for p,g in graphs.items()},single={p:g.summary() for p,g in graphs.items()},isolation=masks,**many(graphs,prior))
if __name__=='__main__':
    data=build()
    if sys.argv[1:]==['--report']:
        print(json.dumps(data,indent=1,ensure_ascii=False,sort_keys=True))
    else:
        need(len(sys.argv)==1,'usage')
        need((json.dumps(data,indent=1,ensure_ascii=False,sort_keys=True)+'\n').encode()==(here/'results.json').read_bytes(),'report bytes')
        print(packed(dict(status='JOINT_GRAPH_MATCH',base=data['curator_recomputed'],
                          extended=data['extended']['canonical'],sizes=data['products'])))
