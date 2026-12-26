"""R5.1. Independent finite transducer. No imports of previous graph engines."""
from collections import Counter, deque
from typing import NamedTuple
import json

def need(x,label):
    if not x: raise ValueError(label)
def packed(x):
    return json.dumps(x, separators=(',',':'),sort_keys=True,ensure_ascii=False)
def eq(a,b,label):
    if packed(a)!=packed(b): raise ValueError((label,a,b))

KEY=(81,82,302,701,311,705)
F=(KEY,44,760,134,1,10,45)
R=(F,709,276,410,20,15,30)
NOQ=((0,)*6,(0,)*4)
EMPTY=(NOQ,(0,)*6,0,0,0)
EMPTY_H=(False,((0,)*5,)*3,((0,)*7,)*4,0)
EVENTS=set('''inspect reopen pickup deadline release_commit release_denied send send_with_duplicate
lose_credit deliver_credit validation_denied same_body_replay bank_refuses bank_approves_and_stages
bank_commit rollback lookup_authorized lookup_refused lookup_blocked send_query send_query_with_duplicate
lose_query query_expired no_original_evidence read_original reject_unrelated lose_reply late_reject
validate_reply save_rollback_and_discard save_commit'''.split())
TICKS={'pickup','deadline'}
HIDDEN={'lose_credit','deliver_credit','validation_denied','same_body_replay','bank_refuses',
 'bank_approves_and_stages','bank_commit','rollback','lose_query','query_expired',
 'no_original_evidence','read_original','lose_reply'}
REC={'validate_reply','save_commit','save_rollback_and_discard','reject_unrelated','late_reject','lose_reply'}
def check_document(q,a,t):
    echo,key,rid,amount,stamp=a
    need(q==echo and KEY==key and q[0][1:4]==key[:3] and q[0][4:]==(key[3],key[5]),'echo')
    need(q[1][0]<=stamp<=t<q[1][1] and amount==410 and rid>0,'response')
    x=((71,302,3,701,311),(44,705,q[0][0],100,134),(1,10,q[1][0],45,760))
    d=((71,key[2],3,key[3],key[4],44,key[5]),(echo[0][0],100,134,1,key[3],key[5],760),
       (key[5],rid,rid,20,15,30,stamp),(276,410,amount,1,1,1,809))
    return True,x,d,t

class Buyer(NamedTuple):
    case:str='R'
    cold:bool=False
    hand:tuple=()
    sent:int=0
    q:tuple=NOQ
    temp:tuple=()
    qsent:int=0
    held:tuple=EMPTY_H
    durable:tuple=EMPTY_H
class Owner(NamedTuple):
    accepted:tuple=()
    staged:int=0
    original:tuple=()
class Channel(NamedTuple):
    requests:tuple=()
    queries:tuple=()
    reply:tuple=EMPTY
    reserved:bool=False  # no second read while the prior answer is held
class Root(NamedTuple):
    buyer:Buyer=Buyer()
    owner:Owner=Owner()
    channel:Channel=Channel()
    phase:int=0
    tag:str='-'  # ghost retained only to reconstruct the old R4 audit
    def allowed(self,p):
        b,o,c,t,_=self
        a={'reopen','inspect'}
        if t<2:a.add(('pickup','deadline')[t])
        a.add('release_commit' if b.case=='R' and not b.cold and not t else 'release_denied')
        if b.hand:a.update(('send','send_with_duplicate'))
        if b.cold:
            if b.case=='U' and t<(1 if p=='ordinal' else 2):a.update(('lookup_authorized','lookup_refused'))
            else:a.add('lookup_blocked')
        if b.temp:
            a.add('send_query')
            if p=='duplicate':a.add('send_query_with_duplicate')
        if b.case=='P':a.add('reject_unrelated')
        if b.held[0]:a.update(('save_rollback_and_discard','save_commit'))
        if c.requests:
            a.add('lose_credit')
            if not o.accepted:a.add('deliver_credit')
        if o.staged:a.update(('bank_commit','rollback'))
        elif o.accepted:
            if t:a.add('validation_denied')
            elif o.original:a.add('same_body_replay')
            else:a.update(('bank_refuses','bank_approves_and_stages'))
        if c.queries and c.reply==EMPTY and not c.reserved:
            a.update(('lose_query','query_expired' if t==2 else 'read_original' if o.original else 'no_original_evidence'))
        if c.reply!=EMPTY:a.update(('lose_reply','late_reject' if t==2 else 'validate_reply'))
        return a
    def image(self):
        b,o,c,t,tag=self
        n,k=int(bool(o.original)),int(b.durable[0])
        posted=276+134*n
        seen=276+134*k
        h=int(b.held[0])
        g=int(b.q!=NOQ)
        tx='w' if o.staged else 'r' if o.accepted else '-'
        w=(b.case,seen,b.cold,t,bool(b.hand),b.sent,len(c.requests),tx,n,posted,tag,len(c.queries))
        snapshot=c.reply if not h else (b.q,KEY,b.held[2][2][1],b.held[2][3][2],b.held[2][2][-1])
        v=(w,b.q,snapshot,(g+k,k,seen,b.durable),b.held,n,n*709)
        z=(n,k,o.staged,h,int(b.case!='R'),b.sent,g,b.qsent,b.hand,c.requests,o.accepted,o.original,
           b.q,b.temp,c.queries,snapshot,b.held,b.durable,t,b.cold)
        return v,z
    def act(self,p,e):
        need(e in self.allowed(p),'disabled')
        b,o,c,t,tag=self
        kind=-1
        resp=EMPTY
        now=(20,60,100)[t]
        output=[0,0,0,0,0,False,0,False,False,False,0,False]
        if e=='reopen':
            kind=int(bool(b.temp))
            if b.temp:tag='cut'
            if b.held[0]:
                tag='crashed'
                c=c._replace(reserved=False)
            b=b._replace(cold=True,hand=(),temp=(),held=EMPTY_H)
        elif e in TICKS:t+=1
        elif e=='release_commit':
            b=b._replace(case='U',hand=F)
            output[0]=1
        elif e in ('send','send_with_duplicate'):
            c=c._replace(requests=(b.hand,)*(1+int(e!='send')))
            b=b._replace(hand=(),sent=b.sent+1)
            output[1]=output[6]=1
        elif e in ('deliver_credit','lose_credit'):
            if e=='deliver_credit':o=o._replace(accepted=c.requests[0])
            c=c._replace(requests=c.requests[1:])
        elif e=='bank_approves_and_stages':o=o._replace(staged=1)
        elif e=='bank_commit':
            need(o.accepted==F and not o.original,'fixed operation')
            o=Owner(original=R)
            output[2]=1
        elif e in ('bank_refuses','validation_denied','same_body_replay','rollback'):
            o=o._replace(accepted=(),staged=0)
        elif e=='lookup_authorized':
            q=((9001+t*2,81,82,302,701,705),(now,100,1,1))
            b=b._replace(case='P',temp=q,q=q)
            output[3]=1
            output[5]=p=='ordinal'
            tag,kind='hand',3
        elif e=='lookup_refused':kind=2
        elif e=='lookup_blocked':kind=1
        elif e in ('send_query','send_query_with_duplicate'):
            kind=1+int(e!='send_query')
            c=c._replace(queries=(b.temp,)*kind)
            b=b._replace(temp=(),qsent=b.qsent+1)
            tag='in_transit'
            output[4],output[6]=1,2
        elif e in ('lose_query','query_expired','no_original_evidence','read_original'):
            tag,kind={'lose_query':('lost_request',1),'query_expired':('expired_request',2),
                      'no_original_evidence':('absent',3),'read_original':('reply',5)}[e]
            if e=='read_original':
                r=o.original
                resp=(c.queries[0],r[0][0],r[1],r[3],now)
            c=c._replace(queries=c.queries[1:],reply=resp)
        elif e in REC:
            kind=1
            if e in ('validate_reply','lose_reply','late_reject'):
                tag={'validate_reply':'checked','lose_reply':'lost_reply','late_reject':'expired_answer'}[e]
                if e=='validate_reply':
                    b=b._replace(held=check_document(b.q,c.reply,now))
                    output[9]=True
                c=c._replace(reply=EMPTY,reserved=e=='validate_reply')
            if e=='save_commit':
                b=b._replace(case='S',durable=b.held,held=EMPTY_H)
                c=c._replace(queries=(),reserved=False)
                output[9:]=[True,1,True]
                tag,kind='done',2
            if e=='save_rollback_and_discard':
                b=b._replace(held=EMPTY_H)
                c=c._replace(reserved=False)
                tag='discarded'
        else:need(e in ('inspect','release_denied'),'unhandled')
        display=(b.case,410,709) if b.durable[0] else (b.case,276,0)
        return Root(b,o,c,t,tag),(*output,display,resp,kind)
