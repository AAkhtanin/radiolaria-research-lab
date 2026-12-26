"""Read a deliberately tiny subset of the actual Rattle source. No eval, no compilation."""
import json,re,operator
from pathlib import Path
from functools import lru_cache
ROOT=Path(__file__).resolve().parents[1]
data=json.loads((ROOT/'model/oracle.json').read_bytes())
def need(c,label):
    if not c: raise ValueError(label)
def group(seq,k):
    need(all(type(n)==int and 0<=n<2**64 for n in seq),'u64')
    return tuple(tuple(seq[i:i+k]) for i in range(0,len(seq),k))
def ctx(seq):
    need(len(seq)==15,'context')
    return group(seq,5)
def doc(seq):
    need(len(seq)==28,'document')
    return group(seq,7)
X,D,V=ctx(data['x']),doc(data['d']),data['v']
ZERO=False,ctx([0]*15),doc([0]*28),0
L=1,0,276,ZERO
H=True,X,D,V
DX=doc([*data['d'][:7],data['swap_query'],*data['d'][8:]])
class Parser:
    def __init__(self,body):
        p=re.sub('//[^\n]*','',body)
        self.a=re.findall(r'[a-zA-Z_]\w*|\d+|==|<=|[^\s]',p)+['END']
    def take(self,s=None):
        v=self.a.pop(0)
        need(s is None or s==v,'expected '+str(s)+' got '+v)
        return v
    def atom(self):
        t=self.take()
        if t=='if':
            pred=self.expr()
            self.take('{'); yes=self.expr(); self.take('}'); self.take('else'); self.take('{'); no=self.expr(); self.take('}')
            return lambda e:yes(e) if pred(e) else no(e)
        if t=='!':
            p=self.atom()
            return lambda e:not p(e)
        if t=='(':
            args=[self.expr()]
            while self.a[0]==',':
                self.take();args.append(self.expr())
            self.take(')')
            if len(args)==1:return args[0]
            return lambda e:tuple(a(e) for a in args)
        if t.isdecimal():return lambda e:int(t)
        if t in ('true','false'):return lambda e:t=='true'
        need(t.isidentifier(),'unsupported token '+t)
        indexes=[]
        while self.a[0]=='.':
            self.take();indexes.append(int(self.take()))
        def lookup(e):
            v=e[t]
            for i in indexes:v=v[i]
            return v
        return lookup
    def expr(self):
        first=self.atom()
        if self.a[0] in ('<','<=','=='):
            cmp={'<':operator.lt,'<=':operator.le,'==':operator.eq}[self.take()]
            right=self.atom()
            return lambda e:cmp(first(e),right(e))
        args=[first]
        while self.a[0]=='&':
            self.take();args.append(self.atom())
        if len(args)==1:return first
        return lambda e:all([f(e) for f in args])
    def read(self,names):
        bindings=[]
        while self.a[0]=='let':
            self.take();name=self.take()
            if self.a[0]==':':self.take();self.take('Slot')
            self.take('=');bindings.append((name,self.expr()));self.take(';')
        ret=self.expr()
        need(self.a==['END'],'tail')
        def run(*args):
            env=dict(zip(names,args,strict=True))
            for n,f in bindings:env[n]=f(env)
            return ret(env)
        return run
def parse(src):
    funcs={}
    for frag in src.split('#[total]')[1:]:
        head,body=frag.strip().split('\n{\n',1)
        m=re.fullmatch(r'pub fn (\w+)\((.*?)\) -> Step',head.splitlines()[0])
        need(m and body.endswith('}'),'shape')
        names=[s.split(':')[0].strip() for s in m[2].split(',') if s]
        need(m[1] not in funcs,'duplicate')
        funcs[m[1]]=Parser(body[:-1]).read(names)
    need(list(funcs)==['initial','validate_reply','save_commit','reopen','other'],'functions')
    return funcs
@lru_cache(None)
def load(implementation):
    need(implementation in ['A','B','A2'],'letter')
    return parse((ROOT/'series'/implementation/'target/src/lib.rt').read_text())
@lru_cache(None)
def transition(event, mode, seen, k, held, phase, implementation='A'):
    local=(mode,k,seen,H if mode==2 else ZERO)
    h=H if held else ZERO
    f=load(implementation)
    if event=='initial':r=f['initial']()
    elif event in ('validate_reply','late_reject','reject_unrelated'):
        r=f['validate_reply'](local,h,X,DX if event=='reject_unrelated' else D,(V,60,100)[phase],True)
    elif event in ('save_commit','save_rollback_and_discard'):
        r=f['save_commit'](local,h,X,D,event=='save_commit')
    else:
        need(event in ('reopen','other'),'outside projection '+event)
        r=f[event](local,h)
    a,l,h1,(write,send,post,grant)=r
    need(l[3]==(H if l[0]==2 else ZERO),'durable evidence')
    if event=='validate_reply':need(h1==(True,X,D,(V,60,100)[phase]),'checked contents')
    elif event=='reject_unrelated' and a:need(h1==(True,X,DX,(V,60,100)[phase]),'mutant')
    else:need(h1==(ZERO if event in ('reopen','save_commit','save_rollback_and_discard') else h),'slot')
    return dict(mode=l[0],seen=l[2],k=l[1],held=h1[0],accepted=a,send=send,post=post,grant=grant,write=write)
