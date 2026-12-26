"""Adversarial controls over fresh copies or one fresh input each. No bad state is propagated."""
from product import *

def controls(graphs):
    result={}
    def require_refusal(name,predicate):
        need(not predicate(),'unexpected acceptance '+name)
        result[name]='REJECT'
    for p,g in graphs.items():
        blank=g.s[0]
        sent=blank.act(p,'release_commit')[0]
        pre=g.to(0,BASE)
        held=g.to(pre,[V])
        # Same local fields, clocks and position in two independent namespaces.
        a=make(0,g,pre,V,BASE+['inspect'])
        b=make(1,g,held,S,BASE+[V])
        need(g.to(0,BASE+['inspect'])==a.vertex and b.vertex==held,'align attempts')
        check_batch(a,b)
        for dest,other in ((a,b),(b,a)):
            key=dest.binding(True)
            tag,report=other.attest(True)
            need(key[1:]==tag[1:] and key[0]!=tag[0],'namespace-only collision')
            need(routed(key[1:],(tag[1:],report))==report,'negative control needs namespace')
            require_refusal(p+'-wrong-namespace-'+str(dest.root),
                            lambda:routed(key,(tag,report)) is not None)
        # Serial execution rules out a swap of the two live calls, not a stale result.
        gs=(g,g)
        prefix=merge(BASE+['inspect'],BASE+[V],False)
        before=run(gs,prefix+[(1,S)])[0]
        need(before==(pre,g.to(held,[S])),'serial')
        require_refusal(p+'-prior-B-report',lambda:routed(a.binding(True),b.attest(True)) is not None)
        need(wire(a.cap,b.reported)==(3,0),'serial unchecked')
        require_refusal(p+'-prior-B-aggregate',lambda:1+int(wire(a.cap,b.reported)[0]==3)==1)
        # Structural edge omissions must be observed by the positive tests.
        for name,edges in (
            ('deny-everything',{}),
            ('freeze-save',{i:{e:y for e,y in m.items() if e!=S} for i,m in g.edges.items()}),
            ('freeze-second',{i:{e:y for e,y in m.items() if e=='inspect'} for i,m in g.edges.items()})
        ):
            class Halt:
                profile=p
                s=g.s
            broken=Halt()
            broken.edges=edges
            for k,scenario in enumerate(((g,broken),(broken,g))):
                try:positives(scenario)
                except KeyError:result[p+'-'+name+'-'+str(k)]='REJECT_MISSING_EDGE'
                else:raise ValueError('insufficient positive checks')
        positive=positives(gs)
        need(all(g.s[z].buyer.durable[0] for z in positive['both_closed']),'positive restoration')
        # One local tick leaves the other authorization live. A world tick changes both.
        skew=run(gs,[(0,'pickup')])[0]
        both=run(gs,[(2,'pickup')],True)[0]
        need('release_commit' in g.edges[skew[1]] and 'release_commit' not in g.edges[both[1]],'clock assumption')
        require_refusal(p+'-clock-commutes',lambda:skew==both)
        # Local release and send effects checked even before the first bank event.
        new,tag=lift(g,0,(0,0),'release_commit')
        expected=(g.s[new[0]],g.s[new[1]])
        need(expected==(sent,blank) and not sent.owner.original,'pre-effect')
        require_refusal(p+'-touch-other-permission',lambda:(sent,sent)==expected)
        require_refusal(p+'-wrong-ledger',lambda:(1,tag[1])==tag)
        with_copy=g.to(0,['release_commit','send_with_duplicate'])
        foreign=g.s[with_copy]
        need(len(foreign.channel.requests)==2 and not foreign.owner.original,'before owner')
        bad=foreign._replace(channel=foreign.channel._replace(requests=foreign.channel.requests[1:]))
        require_refusal(p+'-drop-other-copy',lambda:(sent,bad)==(sent,foreign))
        # New observations can change the deadline lemma, but only in an expanded state machine.
        first=g.to(0,BASE+['pickup','deadline','late_reject'])
        blocked=g.s[first]
        need(blocked.owner.original and blocked.phase==2 and not blocked.buyer.held[0]
             and not blocked.buyer.durable[0] and S not in g.edges[first],'expired without evidence')
        result[p+'-extra-authority-boundary']=dict(vertex=first,
                   prefix=BASE+['pickup','deadline','late_reject'],
                   outside='Post-expiry rescue with a fresh grant and new verification is not an R4 edge.')
    return result

def pressure(graphs):
    per={}
    for p,g in graphs.items():
        more=Counter()
        first={}
        for i,s in g.s.items():
            if not s.channel.reserved:continue
            mutant=s._replace(channel=s.channel._replace(reserved=False))
            extras=mutant.allowed(p)-s.allowed(p)
            for e in sorted(extras):
                more[e]+=1
                first.setdefault(e,dict(vertex=i,prefix=g.paths[i],phase=s.phase))
            if extras:more['states']+=1
        per[p]=dict(additional=more,examples=first)
    eq(per['duplicate']['additional'],dict(lose_query=27,read_original=15,query_expired=12,states=27),'slot pressure')
    return per
