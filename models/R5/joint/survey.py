from product import *
from collections import defaultdict

def rebuild(g):
    c,a=Counter(),{}
    for x in cases(g,0,V):
        i=x.successor
        active=g.s[i]
        can=bool(x.cap)
        for cut in CUT:
            j=g.to(i,[cut])
            need(not g.s[j].buyer.held[0] and S not in g.edges[j],'prior slot discarded')
            need(('read_original' in g.edges[j])==can,'availability')
            if not can:continue
            second=g.to(j,['read_original',V])
            saved=g.to(second,[S])
            fresh=g.s[second].buyer.held
            need(g.s[saved].buyer.durable==fresh,'fresh stored')
            identical=fresh==active.buyer.held
            c[cut+'_'+('identical' if identical else 'different')]+=1
            # A prior successful validation and a fresh equal validation have different occurrence keys.
            old=x.attest(True)
            new=make(0,g,g.to(j,['read_original']),V,g.paths[x.vertex]+(V,cut,'read_original'))
            need(routed(new.binding(True),old) is None,'stale accepted')
            need(routed(new.binding(True),new.attest(True))==(True,0),'fresh rejected')
            # Delaying before use can make the spare copy unusable.
            until=['pickup','deadline'][active.phase:]
            later=g.to(i,until)
            need(g.s[later].buyer.held==active.buyer.held and S in g.edges[later],'slot expiry')
            later=g.to(later,[cut])
            need('read_original' not in g.edges[later] and 'query_expired' in g.edges[later],'expired spare')
            a.setdefault(cut+'_'+('equal' if identical else 'unequal'),
                         dict(first=g.paths[x.vertex]+(V,),then=[cut,'read_original',V,S],discarded_at=j,
                              second_validation=second,after_save=saved,
                              alternative_wait=until+[cut,'query_expired']))
        c['can_use_old_copy' if can else 'no_copy']+=1
    return c,a

def matched(gs):
    left,right=gs
    counts=Counter()
    witness={}
    for x,y in product(cases(left,0,V),cases(right,1,S)):
        phases=x.state.phase==y.state.phase
        copies=x.cap==y.cap
        p=achieve(gs,x,y,False)
        if phases:achieve(gs,x,y,True)
        good,bad=check_batch(x,y)
        counts['all']+=1
        counts['same_phase']+=int(phases)
        counts['same_unaddressed_outputs']+=int(copies)
        counts['same_phase_and_copies']+=int(phases and copies)
        counts['same_phase_copies_and_spare']+=int(phases and copies and x.cap>0)
        diff=sum(z[1] for z in bad)-sum(z[1] for z in good)
        need(diff==y.cap-x.cap,'copy diff')
        counts['copy_delta_'+str(diff)]+=1
        if phases and copies and x.cap>0:witness.setdefault('spare',(x,y))
        if diff:witness.setdefault('delta_'+str(diff),(x,y))
        if not phases:witness.setdefault('local_clocks_only',(x,y))
    return counts,{k:example(x,y) for k,(x,y) in witness.items()}

def product_counts(gs):
    a,b=gs
    n=[Counter(s.phase for s in g.s.values()) for g in gs]
    nonclock=[Counter(g.s[i].phase for i,m in g.edges.items() for e in m if e not in TICKS) for g in gs]
    def dot(x,y,phases=range(3)):return sum(x[t]*y[t] for t in phases)
    return dict(independent_vertices=len(a.s)*len(b.s),
                local_edges=a.size*len(b.s)+b.size*len(a.s),
                independent_squares=a.size*b.size,
                synchronous_vertices=dot(*n),synchronous_ticks=dot(*n,range(2)),
                synchronous_local_edges=dot(nonclock[0],n[1])+dot(nonclock[1],n[0]),
                synchronous_nontick_squares=dot(*nonclock))

def extended(graphs):
    # Partition by all fields used by the predicates tested below.
    groups=defaultdict(list)
    for p,g in graphs.items():
        for e in sorted(REC):
            for x in cases(g,0,e):
                s=x.state
                need(s.buyer.case=='P' and not s.buyer.durable[0],'all receivers start pending')
                key=(p,e,s.phase,x.cap,x.reported,int(bool(s.owner.original)),s.buyer.sent)
                groups[key].append(x)
                n=g.s[x.successor]
                for other in ((True,0),(True,1),(False,0)):
                    mode,k=wire(x.cap,other)
                    need((mode==3)==(other[1]==1) and k==(0 if other[1] else x.cap),'response map')
                need(wire(x.cap,x.reported)==('RUPS'.index(n.buyer.case),len(n.channel.queries)),'actual local map')
    total=Counter()
    dangerous=Counter()
    examples={}
    for (lk,ll),(rk,rr) in product(groups.items(),repeat=2):
        n=len(ll)*len(rr)
        total['ordered_pairs']+=n
        p,e,t,c,r,bank,sent=lk
        q,f,u,d,s,other_bank,other_sent=rk
        original=(wire(c,r),wire(d,s))
        changed=(wire(c,s),wire(d,r))
        same_ph=t==u
        if same_ph:total['shared_clock_possible']+=n
        if r==s: total['even_reports_identical']+=n
        if changed==original:
            need(r[1]==s[1],'equal post but different writes')
            total['both_outputs_identical']+=n
            continue
        total['both_outputs_wrong']+=n
        need((original[0]!=changed[0] and original[1]!=changed[1] and r[1]!=s[1]),'wrong per root')
        if sorted(original)==sorted(changed):total['wrong_but_same_multiset']+=n
        if r[1]==1:continue  # Canonical orientation: A gets the false positive.
        need(s[1]==1 and f==S and e!=S,'orientation')
        dangerous['all_false_positive_A']+=n
        dangerous['from_'+e]+=n
        if p==q and same_ph and c==d:dangerous['curator_filter_over_all_labels']+=n
        if not bank:
            need(e=='reject_unrelated','zero owner')
            dangerous['A_not_posted']+=n
            if not sent:
                dangerous['A_never_sent']+=n
                if p==q and same_ph and c==d:
                    dangerous['A_never_sent_same_profile_phase_copies']+=n
                    if t==0 and p=='single' and c==0:
                        x=min(ll,key=lambda z:len(z.graph.paths[z.vertex]))
                        z=min(rr,key=lambda z:len(z.graph.paths[z.vertex]))
                        y=make(1,z.graph,z.vertex,f,z.graph.paths[z.vertex])
                        examples.setdefault('unsent',example(x,y))
    need(sum(map(len,groups.values()))==1680 and total['ordered_pairs']==1680**2,'domain')
    need(total['both_outputs_wrong']==2*dangerous['all_false_positive_A'],'both directions')
    return dict(classes=len(groups),totals=total,canonical=dangerous,examples=examples)

def many(graphs,prior):
    first=graphs['single']
    minimal=initial_example((first,first),prior['minimal_example'])
    per={}
    by_pair={}
    examples={}
    summary=Counter()
    counts=Counter()
    for p,q in product(graphs,repeat=2):
        gs=graphs[p],graphs[q]
        sample=initial_example(gs,prior['minimal_example'])
        control=positives(gs)
        sizes=product_counts(gs)
        stats,wit=matched(gs)
        by_pair[p+'+'+q]=dict(reachable=sizes,swaps=stats,starter=sample,
                              both=control,more=wit)
        summary.update(stats)
        counts.update(sizes)
        if p==q:
            c=stats['same_phase_and_copies']
            r=stats['same_phase_copies_and_spare']
            per[p]=dict(matched_input_pairs=c,refused_swaps_by_context=c,same_aggregate_both_wrong=c)
            if r:per[p]['copy_misassigned']=r
    eq(per,prior['separate_inputs_by_profile'],'curator counts per profile')
    aggregate=Counter()
    for rows in per.values():aggregate.update(rows)
    eq(aggregate,prior['total'],'curator counts')
    return dict(minimal=minimal,curator_recomputed=aggregate,products=counts,validate_save=summary,
                extended=extended(graphs),pairs=by_pair,
                recovery={p:rebuild(g) for p,g in graphs.items()})
