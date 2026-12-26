from actors import *

class Graph:
    def __init__(self,p,ref):
        self.profile=p
        self.paths={0:()}
        self.s={0:Root()}
        self.edges={}
        self.writes=Counter()
        self.depth=Counter()
        index={Root():0}
        seen=set()
        back={}
        for i,e,j,k in ref['edges']:
            need((i,e) not in back,'non deterministic R4')
            back[i,e]=(j,k)
        queue=deque([0])
        while queue:
            i=queue.popleft()
            s=self.s[i]
            eq(s.image(),ref['states'][i],('image',p,i))
            dest=self.edges[i]={}
            for e in sorted(s.allowed(p)):
                seen.add(e)
                v,out=s.act(p,e)
                j,k=back.pop((i,e))
                eq(out,ref['outputs'][k],('output',p,i,e))
                need(index.setdefault(v,j)==j,'two images')
                if j not in self.s:
                    self.s[j]=v
                    self.paths[j]=self.paths[i]+(e,)
                    queue.append(j)
                else:need(self.s[j]==v,'one image')
                if e in HIDDEN:
                    need((s.buyer,s.phase)==(v.buyer,v.phase),'hidden changes buyer')
                    eq((*out[:2],*out[3:12]),(0,0,0,0,False,0,False,False,False,0,False),'hidden effects')
                dest[e]=(j,out)
                changed=''.join(k for k,x,y in zip('BOTCA',s,v) if x!=y)
                self.writes[e,changed]+=1
        need(len(self.s)==len(ref['states'])==len(index) and not back,'R4 size')
        need(seen==EVENTS-({'send_query_with_duplicate'} if p!='duplicate' else set()),'alphabet')
        self.size=sum(map(len,self.edges.values()))
    def to(self,i,actions):
        for e in actions:i=self.edges[i][e][0]
        return i
    def reverse(self):
        predecessor={i:set() for i in self.s}
        for i,m in self.edges.items():
            for j,_ in m.values():predecessor[j].add(i)
        reachable={i for i,s in self.s.items() if s.buyer.case=='S'}
        remain=deque(reachable)
        while remain:
            for i in predecessor[remain.popleft()]-reachable:
                remain.append(i)
                reachable.add(i)
        counts=Counter()
        for i,s in self.s.items():
            if s.phase!=2:continue
            k,h=s.buyer.durable[0],s.buyer.held[0]
            need((i in reachable)==(k or h),'phase 2 iff')
            if k:counts['settled']+=1
            elif h:
                counts['held']+=1
                need(self.s[self.to(i,['save_commit'])].buyer.case=='S','held save')
                for e in ('reopen','save_rollback_and_discard'):
                    need(self.to(i,[e]) not in reachable,'held lost')
            else:
                counts['blocked']+=1
                counts['blocked_posted']+=int(bool(s.owner.original))
                counts['blocked_reply']+=int(s.channel.reply!=EMPTY)
                for j,_ in self.edges[i].values():
                    v=self.s[j]
                    need(v.phase==2 and not v.buyer.held[0] and not v.buyer.durable[0],'absorbing no H')
        return counts
    def summary(self):
        return dict(states=len(self.s),edges=self.size,disabled=len(EVENTS)*len(self.s)-self.size,
                phase2=self.reverse(),changes={e+'→'+x:n for (e,x),n in self.writes.items()})
