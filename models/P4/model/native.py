"""Read a deliberately tiny subset of the actual Rattle source. No eval, no compilation."""
import json,re,operator
from pathlib import Path
from functools import lru_cache
ROOT=Path(__file__).resolve().parents[1]
def need(c,label):
    if not c: raise ValueError(label)
class Parser:
    def __init__(self,body):
        p=re.sub('//[^\n]*','',body)
        self.a=re.findall(r'[a-zA-Z_]\w*|\d+|!=|==|<=|[^\s]',p)+['END']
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
        if self.a[0] in ('<','<=','!=','=='):
            cmp={'<':operator.lt,'<=':operator.le,'!=':operator.ne,'==':operator.eq}[self.take()]
            right=self.atom()
            return lambda e:cmp(first(e),right(e))
        args=[first]
        op=self.a[0]
        while op in ('&','|') and self.a[0]==op:
            self.take();args.append(self.atom())
        if len(args)==1:return first
        return lambda e:(all if op=='&' else any)([f(e) for f in args])
    def read(self,names):
        bindings=[]
        while self.a[0]=='let':
            self.take();name=self.take()
            if self.a[0]==':':self.take();need(self.take() in ('Query','u8','Channel','Answer'),'type')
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
    need(list(funcs)==['authorize_query','send_query','lose_query','read_status','cut_query','receive_frame'],'functions')
    return funcs
@lru_cache(None)
def load(implementation):
    need(implementation in ['A','B','A2'],'letter')
    return parse((ROOT/'series'/implementation/'target/src/lib.rt').read_text())
