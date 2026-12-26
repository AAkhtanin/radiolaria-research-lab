"""Local dependence, accounting and bounds checked at every edge, including joins."""
from actors import *

def exposure(b):
    # Neither the global audit nor transmission counters are available to this reader.
    return (b.case,b.cold,b.hand,b.q,b.temp,b.held,b.durable)

def counts(s):
    b=s.buyer
    return (int(b.case!='R'),b.sent,int(bool(s.owner.original)),int(b.q!=NOQ),b.qsent,int(b.durable[0]))

def tally(s,e,t,z):
    n,k=s.channel,t.channel
    inc=tuple(y-x for x,y in zip(counts(s),counts(t)))
    need(inc==(*z[:5],z[10]) and all(0<=x<=1 for x in counts(t)),'additive ledger')
    need(z[6]==z[1]+2*z[4] and not z[7] and not z[8],'grant command denial')
    need(k.reserved==t.buyer.held[0] and not (k.reserved and k.reply!=EMPTY),'exclusive response slot')
    issued,sent,posts,authorized,qsent,saved=counts(t)
    need(saved<=posts<=sent<=issued and qsent<=authorized<=issued,'sequence')
    need(k.reserved+saved+(k.reply!=EMPTY)<=min(posts,qsent),'reply provenance')
    need(len(k.requests)==len(n.requests)+inc[1]+(e=='send_with_duplicate')-(e in ('deliver_credit','lose_credit')),'copies F')
    consumed=e in ('lose_query','read_original','no_original_evidence','query_expired')
    delta=inc[4]+(e=='send_query_with_duplicate')-int(consumed)-inc[-1]*len(n.queries)
    need(len(k.queries)==len(n.queries)+delta,'copies Q')
    need((t.buyer.case=='S')==bool(saved),'durable display')
    if inc[-1]:need(s.buyer.held[0] and t.buyer.durable==s.buyer.held,'record provenance')
    if s.buyer.held[0] and e not in ('reopen','save_commit','save_rollback_and_discard'):
        need(t.buyer.held==s.buyer.held,'slot survived')
    if s.buyer.durable[0]:need(t.buyer.durable==s.buyer.durable,'record changed')
    if s.owner.original:need(t.owner.original==s.owner.original,'owner original changed')

def local_laws(g):
    buyer={}
    owner={}
    counts=Counter()
    for u,m in g.edges.items():
        s=g.s[u]
        counts['path_inputs']+=len(m)
        for e,(j,z) in m.items():
            t=g.s[j]
            tally(s,e,t,z)
            if e in HIDDEN:
                counts['buyer_silent']+=1
                continue
            action={
             'send_with_duplicate':'send','send_query_with_duplicate':'send_query',
             'release_commit':'release','release_denied':'release',
             'validate_reply':'present','late_reject':'present',
             'lookup_authorized':'ask','lookup_blocked':'ask'
            }.get(e,e)
            inp=s.channel.reply if action=='present' else None
            b=(exposure(s.buyer),s.phase,action,inp)
            result=(exposure(t.buyer),t.phase,z[:12],z[12])
            need(buyer.setdefault(b,result)==result,'buyer hidden dependence')
            counts['buyer_visible']+=1
            if s.owner!=t.owner:raise ValueError('customer changes owner fields')
        for e,(j,z) in m.items():
            t=g.s[j]
            queries=('read_original','no_original_evidence','query_expired')
            act='read' if e in queries else e
            payload=(s.channel.queries[0] if act=='read' else s.channel.requests[0] if e=='deliver_credit' else None)
            if e not in HIDDEN or e in ('lose_credit','lose_query','lose_reply'):
                need(s.owner==t.owner,'foreign owner effect')
                continue
            b=(s.owner,s.phase,act,payload)
            answer=(t.owner,z[2],z[13],z[14])
            need(owner.setdefault(b,answer)==answer,'owner hidden dependence')
            counts['owner_inputs']+=1
    need(counts['buyer_visible']>len(buyer) and counts['owner_inputs']>len(owner),'no equal groups')
    counts.update(buyer_groups=len(buyer),owner_groups=len(owner))
    return counts
