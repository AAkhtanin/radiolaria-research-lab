"""Product by disjoint tagged updates. Only the simulator sees both coordinates."""
from actors import *
from itertools import product
from dataclasses import dataclass

V='validate_reply'
S='save_commit'
CUT=('reopen','save_rollback_and_discard')
BASE='release_commit send deliver_credit bank_approves_and_stages bank_commit reopen lookup_authorized send_query read_original'.split()

def lift(g,i,state,e):
    # The graph and current state are looked up only within coordinate i.
    nxt,z=g.edges[state[i]][e]
    return (nxt,state[1]) if i==0 else (state[0],nxt),(i,z)

def isolated(graph):
    # Arbitrary foreign value cannot be inspected here or converted to an integer.
    sentinel=object()
    checks=0
    for a,m in graph.edges.items():
        for e,(b,z) in m.items():
            for i in (0,1):
                state=(sentinel,a) if i else (a,sentinel)
                out,t=lift(graph,i,state,e)
                need(out[1-i] is sentinel and out[i]==b and t==(i,z),'tagged lift')
                checks+=1
    return checks

def run(gs,events,shared=False,initial=(0,0)):
    state=initial
    log=[]
    for i,e in events:
        if shared and e in TICKS:
            need(i==2,'joint tick required')
            for k,g in enumerate(gs):
                state,tagged=lift(g,k,state,e)
                log.append(tagged)
        else:
            state,tagged=lift(gs[i],i,state,e)
            log.append(tagged)
        if shared:need(gs[0].s[state[0]].phase==gs[1].s[state[1]].phase,'clock skew')
    return state,log

def local(log,i):
    return [z for k,z in log if k==i]

def merge(left,right,shared):
    if not shared:return [(i,e) for i,path in enumerate((left,right)) for e in path]
    it=[iter(left),iter(right)]
    result=[]
    while True:
        ticks=[]
        for i,gen in enumerate(it):
            for e in gen:
                if e in TICKS:
                    ticks.append(e)
                    break
                result.append((i,e))
        if not ticks:return result
        need(len(ticks)==2 and ticks[0]==ticks[1],'cannot synchronize clocks')
        result.append((2,ticks[0]))

def contexts(reuse):
    # Two possible injective name interpretations of the two same-shape graphs.
    # Amounts, flags, event counts and clocks do not undergo renaming.
    return tuple((i,82+i*m,81+i*m,302+i*m,701+i*m, i*m)
                 for i,m in ((0,0),(1,0 if reuse else 10000)))

def scope(key,query,session,number):
    return (*key[:5],query+key[5],session,number)

@dataclass(frozen=True)
class Source:
    root:int
    graph:object
    vertex:int
    event:str
    reopen_count:int
    number:int
    @property
    def state(self):return self.graph.s[self.vertex]
    @property
    def reported(self):return self.graph.edges[self.vertex][self.event][1][9:11]
    @property
    def successor(self):return self.graph.edges[self.vertex][self.event][0]
    @property
    def profile(self):return self.graph.profile
    @property
    def cap(self):return len(self.state.channel.queries)
    def binding(self,reuse):
        return scope(contexts(reuse)[self.root],self.state.buyer.q[0][0],self.reopen_count,self.number)
    def attest(self,reuse):
        # The source is the emitting storage/validator transition. No externally supplied label.
        current=self.state
        if self.event==V: qid=current.channel.reply[0][0][0]
        elif self.event==S: qid=current.buyer.held[2][1][0]
        else: qid=current.buyer.q[0][0]  # local rejection in the originating frame
        target,out=self.state.act(self.profile,self.event)
        need(target==self.graph.s[self.successor] and out[9:11]==self.reported,'issuer')
        key=contexts(reuse)[self.root]
        return (scope(key,qid,self.reopen_count,self.number),out[9:11])

def make(i,g,v,e,path):
    return Source(i,g,v,e,path.count('reopen'),len(path)+1)

def routed(expected,provided):
    tag,rep=provided
    if expected!=tag:return None
    return rep

def wire(n,rep):
    ok,k=rep
    need(type(ok)==bool and type(k)==int and k in (0,1) and k<=ok,'report')
    return (3,0) if k else (2,n)

def check_batch(x,y):
    out=[]
    for reuse in (False,True):
        left,right=x.attest(reuse),y.attest(reuse)
        for dest,own,other in ((x,left,right),(y,right,left)):
            key=dest.binding(reuse)
            need(routed(key,other) is None,'cross routing')
            report=routed(key,own)
            need(report==dest.reported,'positive routing')
            projected=wire(dest.cap,report)
            nxt=dest.graph.s[dest.successor]
            need(projected==('RUPS'.index(nxt.buyer.case),len(nxt.channel.queries)),'own result')
            if reuse:out.append(projected)
    # B bypasses binding by dispatching the other worker's pair of values.
    swapped=(wire(x.cap,y.reported),wire(y.cap,x.reported))
    need(sum(mode==3 for mode,_ in swapped)==sum(mode==3 for mode,_ in out)==1,'aggregate')
    need(out[0]!=swapped[0] and out[1]!=swapped[1],'per-root property')
    need((sorted(out)==sorted(swapped))==(x.cap==y.cap),'equivalence')
    return tuple(out),swapped

def square(gs,source,e,f):
    left,right=((0,e),(1,f))
    x,l=run(gs,[left,right],initial=source)
    y,m=run(gs,[right,left],initial=source)
    need(x==y and l==m[::-1] and l!=m and all(local(l,k)==local(m,k) for k in (0,1)),'commute')
    return x

def cases(g,root,event):
    return [make(root,g,i,event,g.paths[i]) for i,m in g.edges.items() if event in m]

def achieve(gs,x,y,shared):
    a,b=x.graph.paths[x.vertex],y.graph.paths[y.vertex]
    prefix=merge(a,b,shared)
    s,log=run(gs,prefix,shared)
    need(s==(x.vertex,y.vertex),'common prefix')
    for i,path in enumerate([a,b]):
        need(local(log,i)==local(run(gs,[(i,e) for e in path])[1],i),'common prefix log')
    result=square(gs,s,x.event,y.event)
    need(result==(x.successor,y.successor),'joint transfer')
    return prefix

def example(x,y):
    gs=(x.graph,y.graph)
    prefix=achieve(gs,x,y,x.state.phase==y.state.phase)
    a,b=check_batch(x,y)
    def show(z):
        s=z.state
        t=z.graph.s[z.successor]
        return dict(profile=z.profile,from_vertex=z.vertex,to_vertex=z.successor,event=z.event,
                    wired_report=z.reported,phase=s.phase,queries=z.cap,
                    sent=s.buyer.sent,N=int(bool(s.owner.original)),K=int(t.buyer.durable[0]),
                    H=int(t.buyer.held[0]),seen=t.image()[0][0][1])
    return dict(events_before=prefix,operations=[show(x),show(y)],proper=a,swapped=b)

def initial_example(gs,expected):
    a,b=gs
    paths=(BASE,BASE+[V])
    i,j=(g.to(0,path) for g,path in zip(gs,paths))
    x,y=make(0,a,i,V,paths[0]),make(1,b,j,S,paths[1])
    need(len(a.paths[i])==len(paths[0]) and len(b.paths[j])==len(paths[1]),'shortest for these vertices')
    need(len(paths[0])==min(len(a.paths[v]) for v in a.edges if V in a.edges[v]),'shortest validate')
    need(len(paths[1])==min(len(b.paths[v]) for v in b.edges if S in b.edges[v]),'shortest save')
    prefix=merge(*paths,True)
    need(run(gs,prefix,True)[0]==(i,j),'minimal')
    out,wrong=check_batch(x,y)
    post=square(gs,(i,j),V,S)
    actual=dict(profile=a.profile,prefix=paths[0],extra_step_B=paths[1][-1],current=[V,S],
                inputs=[x.reported,y.reported],proper=out,swapped=wrong,
                truth_K=[int(g.s[idx].buyer.durable[0]) for g,idx in zip(gs,post)])
    if a.profile==b.profile=='single':eq(actual,expected,'curator example')
    return dict(events_before=prefix,vertices=[i,j],after=post,actual=actual,second_profile=b.profile)

# A compact trace uses the R4 certificate's vertex indices, always profile-qualified.
def positives(gs):
    alt='release_commit send reopen lookup_authorized send_query deliver_credit bank_approves_and_stages bank_commit read_original'.split()
    paths=[BASE+[V],alt+[V]]
    both=merge(*paths,True)
    checkpoint=run(gs,both,True)[0]
    done=square(gs,checkpoint,S,S)
    need(all(g.s[z].buyer.case=='S' for g,z in zip(gs,done)),'both close')
    # A timely validation retained through expiry can be saved late on either side.
    late=both+[(2,'pickup'),(2,'deadline'),(1,S),(0,S)]
    late_end=run(gs,late,True)[0]
    need(all(g.s[z].buyer.case=='S' and g.s[z].phase==2 for g,z in zip(gs,late_end)),'held through expiry')
    kept=run(gs,[(0,'reopen'),(1,'reopen')],initial=late_end)[0]
    need(kept==late_end,'durable reopened')
    # Query absent before late owner decision, second worker settles early.
    pa='release_commit send reopen lookup_authorized send_query no_original_evidence deliver_credit bank_approves_and_stages pickup deadline rollback'.split()
    pb=BASE+[V,S,'pickup','deadline']
    hidden=merge(pa,pb,True)
    worlds=[]
    customer_traces=[]
    for last in ('rollback','bank_commit'):
        e=[(i,last if i==0 and a=='rollback' else a) for i,a in hidden]
        s,log=run(gs,e,True)
        labels=[(k,a) for i,a in e for k in ((0,1) if i==2 else (i,))]
        need(len(labels)==len(log),'audit length')
        shown=[]
        for (k,a),(i,out) in zip(labels,log):
            need(k==i,'preserve address')
            if a not in HIDDEN:shown.append((k,a,out[:13]))
        customer_traces.append(shown)
        worlds.append((gs[0].s[s[0]],gs[1].s[s[1]],s))
    need(customer_traces[0]==customer_traces[1],'hidden decision leaked')
    need(worlds[0][0].buyer==worlds[1][0].buyer and worlds[0][0].owner!=worlds[1][0].owner
         and worlds[0][0].buyer.case=='P' and worlds[0][1].buyer.case=='S'
         and worlds[0][1]==worlds[1][1],'ambiguous alpha')
    return dict(prepared=both,prepared_at=checkpoint,both_closed=done,late=late,retained_after_reopen=kept,
                hidden=hidden,alternative='bank_commit replaces rollback',possible=[w[2] for w in worlds])
