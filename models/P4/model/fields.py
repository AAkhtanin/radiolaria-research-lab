"""R3.4 field boundary controls. Python 3.10+, local source interpretation."""
from collections import Counter
from itertools import product
from hashlib import sha256
from pathlib import Path
import json, sys
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
from native import load

def need(test,name):
    if not test: raise ValueError(name)

def put(xs,path,value):
    if not path:return value
    k,*tail=path
    return xs[:k]+(put(xs[k],tail,value),)+xs[k+1:]

def enc(d):
    return json.dumps(d,sort_keys=True,separators=(',',':'),ensure_ascii=False).encode()

hidden_ok=(False,1,1,False,0)
key=(101,203,307,401,503,607)
receipt=829
posted=((1,410,0,receipt,key),hidden_ok)
inflight=((0,276,0,0,key),(False,1,1,False,1))
staged=((0,276,2,0,key),hidden_ok)
pending=(True,2,True,key,100,60)
unknown=put(pending,(1,),1)
gate=(True,401,False,False,9001,59,59)
signed=(True,True,80,83,True)
query=((9001,101,203,307,401,607),(59,100,1,1))
zkey=(0,)*6
noquery=(zkey,(0,)*4)
never=(0,0,False,0,noquery)
packet=(1,0,True,0,query)
waiting=(1,1,False,1,query)
copy=(1,1,False,2,query)
removed=(1,1,False,0,query)
cut=(1,0,False,0,query)
silence=(noquery,zkey,0,0,0)
effects=(0,0,0,0,0,False)
noq=(0,0,False)
flags=(False,True)
max64=2**64-1

def expect(f,l,c,code,answer=silence,traffic=noq):
    return f,l,c,code,answer,effects,traffic

def check(got,expected):
    if got==expected and enc(got)==enc(expected):return
    for i,name in enumerate(['frame','local','channel','code','answer','effects','traffic']):
        if enc(got[i])!=enc(expected[i]):raise ValueError(name)
    raise ValueError('shape')

def run():
    cfg=json.loads((HERE/'prior.json').read_bytes())
    need(cfg['expected_original_effects']==list(effects),'prior effects')
    need(cfg['read']==dict(no_packet_or_busy=0,refusal=1,expired=2,no_original_evidence=3,mismatch=4,read_original=5),'prior read')
    libs=[load(k) for k in ('A','B','A2')]
    seen=set();counts=Counter();hits=Counter();mutants=Counter();proof=sha256()
    examples={};control_info={}
    def probe(group,name,args,spec,tag=None):
        # JSON equality includes bool vs number. Dedupe by input, across all families.
        token=enc((name,args))
        out=tuple(lib[name](*args) for lib in libs)
        a,b,a2=out
        try:
            check(a,spec);check(a2,spec)
            changed=(name=='read_status' and spec[3]==3)
            check(b,put(spec,(5,4),1) if changed else spec)
        except ValueError as err:raise ValueError((name,group,args,spec,out)) from err
        if token not in seen:
            seen.add(token);counts[group]+=1;hits[name+'/'+str(spec[3])]+=1
            proof.update(enc((name,args,out))+b'\n')
        if tag:
            need(tag not in examples,'duplicate example')
            examples[tag]=dict(function=name,args=args,A=a,B_original_effects=b[5])
        return a
    def corrupt(label,spec,alterations):
        # A single local context. Reject a changed output and recover the actual A.
        for name,idx,value in alterations:
            mutant=put(spec,idx,value)
            why=('frame','local','channel','code','answer','effects','traffic')[idx[0]]
            try:check(mutant,spec)
            except ValueError as ex:need(str(ex)==why,'wrong reason')
            else:raise ValueError('control '+name)
            call=examples[label]
            check(libs[0][call['function']](*call['args']),spec)
            mutants[name]+=1;control_info[name]=(label,idx,value,why)
    def auth(group,f,l,c,g,code,tag=None):
        # The expected decision is public input to this helper.
        state=put(l,(1,),2) if code==3 else l
        q=((g[4],*l[3][:4],l[3][5]),(g[6],l[4],1,1))
        channel=(1,c[1],True,c[3],q) if code==3 else c
        traffic=(1,0,g[2]) if code==3 else noq
        return probe(group,'authorize_query',(f,l,c,g),expect(f,state,channel,code,traffic=traffic),tag)
    # Disjoint boundary rows instead of numeric approximations of time.
    for ordinal,ticket,clocks in [(False,False,{0,59,60,61,99}),(False,True,{0,59,60,61,99}),
                                   (True,False,set()),(True,True,{0,59})]:
        for confirm,t in product(flags,(0,59,60,61,99,100,101,max64)):
            g=(confirm,401,ordinal,ticket,9001,t,t)
            code=(3 if confirm else 2) if t in clocks else 1
            auth('gate_times',inflight,unknown,never,g,code)
    for cold,role,row,prior,right_id,consent in product(flags,(0,1,2,3,255),flags,(0,1,255),flags,flags):
        l=(cold,role,row,key,100,60)
        g=(consent,401 if right_id else 402,False,False,9001,59,59)
        valid=(cold,role,row,prior,right_id)==(True,1,True,0,True)
        code=(3 if consent else 2) if valid else int(cold)
        auth('gate_state',inflight,l,put(never,(0,),prior),g,code)
    # Reachable representatives and deliberately inconsistent typed frames.
    # Keep the same local state, status channel and gate through all variants.
    hidden=(inflight,staged,posted,((0,276,0,0,key),(False,1,0,False,0)),
        ((0,276,1,0,key),hidden_ok),((0,276,0,0,key),hidden_ok),
        ((255,65535,255,max64,(max64,)*6),(True,255,255,True,255)),
        ((1,0,2,0,zkey),(True,0,0,False,1)))
    receiver_cases=[(unknown,never,gate,3),(unknown,never,put(gate,(0,),False),2),
                    (pending,packet,gate,1),(put(unknown,(0,),False),never,gate,0)]
    for l,c,g,decision in receiver_cases:
        tails=[enc(auth('hidden_frame',f,l,c,g,decision)[1:]) for f in hidden]
        need(len(set(tails))==1,'locality')
    # Demonstrate boundary assumptions instead of silently discarding bad inputs.
    for name,g in [('zero_token',put(gate,(4,),0)),('signed_at_U',(True,401,False,False,9001,99,100))]:
        auth('limit',inflight,unknown,never,g,3,name)
    auth('limit',inflight,unknown,(0,1,False,1,noquery),gate,3,'stale_sent_without_grant')
    for a,s,h,n in product((0,1,2),(0,1,2),flags,(0,1,2,3,255)):
        c=(a,s,h,n,query)
        for duplicate,enabled in product(flags,flags):
            transmitted=(a,s,h,n)==(1,0,True,0) and (not duplicate or enabled)
            count=(2 if duplicate else 1) if transmitted else 0
            target=(copy if duplicate else waiting) if transmitted else c
            probe('dispatch','send_query',(inflight,pending,c,duplicate,enabled),
                  expect(inflight,pending,target,count,traffic=(0,int(transmitted),False)))
        probe('cut','cut_query',(inflight,pending,c),expect(inflight,pending,put(c,(2,),False),int(h)))
        for busy in flags:
            take=not busy and c in (waiting,copy)
            target=put(c,(3,),n-1) if take else c
            probe('loss','lose_query',(posted,pending,c,busy),expect(posted,pending,target,int(take)))
            probe('read_queue','read_status',(posted,pending,c,signed,busy),
                  expect(posted,pending,target,5 if take else 0,(query,key,receipt,410,83) if take else silence))
    for saved,role in product(flags,(0,1,2,3,255)):
        l=put(pending,(1,),role);code=0 if role!=2 else 1+int(saved)
        out=(True,3,False,key,100,60) if code==2 else l
        probe('P3_projection','receive_frame',(posted,l,waiting,saved),
              expect(posted,out,removed if code==2 else waiting,code))
    def read(tag,code,f=posted,q=query,e=signed,l=pending,group='read_context'):
        answer=(q,f[0][4],f[0][3],410,e[3]) if code==5 else silence
        args=(f,l,put(waiting,(4,),q),e,False)
        return probe(group,'read_status',args,expect(f,l,put(removed,(4,),q),code,answer),tag)
    for t,expected in [(0,1),(58,1),(59,5),(60,5),(99,5),(100,2),(101,2),(max64,2)]:
        read('read_at_'+str(t),expected,e=(True,True,t,t,True),group='read_times')
    read('answer_at_deadline',5,e=(True,True,99,100,True))
    read('answer_before_query',5,e=(True,True,80,58,True),group='limit')
    read('signature_at_deadline',2,q=put(query,(1,0),100),e=(True,True,100,100,True))
    read('invalid_at_deadline',1,e=(False,True,100,100,True))
    read('bad_signature',1,e=put(signed,(0,),False))
    read('bad_role',1,e=put(signed,(1,),False))
    read('bad_original',4,e=put(signed,(4,),False))
    for label,idx,value,code in [
        ('different_Q_token',(0,0),9002,5),('different_bank',(0,1),102,1),
        ('different_payer',(0,2),204,4),('different_case',(0,3),300,4),('different_operation',(0,4),400,3),
        ('different_body',(0,5),608,4),('future_query',(1,0),81,1),('expired_U',(1,1),80,2),
        ('different_kind',(1,2),2,1),('different_scope',(1,3),0,1)]:
        read(label,code,q=put(query,idx,value))
    for label,idx,value,code in [('bad_N',(0,0),2,4),('bad_snapshot',(0,1),400,4),
        ('missing_receipt',(0,3),0,4),('wrong_owner_case',(0,4,2),308,4),
        ('debit_not_in_Q',(0,4,4),504,5),('row_with_staged_tx',(0,2),2,5)]:
        read(label,code,f=put(posted,idx,value),group='row')
    for label,f in [('in_flight',inflight),('staged',staged),('post',posted)]:
        read(label,5 if f==posted else 3,f=f)
    read('empty_unrelated_case',3,f=staged,q=put(query,(0,3),308))
    read('empty_unverified_row',3,f=staged,e=put(signed,(4,),False))
    read('no_local_pending_at_bank',5,l=unknown,group='limit')
    # Read is independent of customer journal, and committed input takes priority
    # over tx markers outside the reachable profile.
    hidden_locals=(pending,unknown,(False,255,False,zkey,max64,0))
    for f,code in [(posted,5),(inflight,3),(staged,3)]:
        results=[read(None,code,f=f,l=l,group='hidden_local') for l in hidden_locals]
        need(len({enc(x[2:]) for x in results})==1,'owner used buyer journal')
    a=auth('journey',inflight,unknown,never,gate,3,'issued')
    z=probe('journey','cut_query',a[:3],expect(inflight,pending,cut,1),'cut')
    auth('journey',*z[:3],gate,1,'blocked_after_cut')
    probe('journey','send_query',z[:3]+(False,True),expect(inflight,pending,cut,0),'no_send_after_cut')
    d=probe('journey','send_query',a[:3]+(True,True),expect(inflight,pending,copy,2,traffic=(0,1,False)),'one_send')
    x=probe('journey','read_status',d[:3]+(signed,False),expect(inflight,pending,waiting,3),'empty_first')
    # External commit between reads. No grant or dispatch between those reads.
    probe('journey','read_status',(posted,*x[1:3],signed,False),
          expect(posted,pending,removed,5,(query,key,receipt,410,83)),'second_copy')
    for label,changes in [
        ('issued',[('refuse_everything',(3,),1),('consume_without_ordinal',(6,2),True),('second_approval',(6,0),2)]),
        ('one_send',[('two_transmissions',(6,1),2),('grant_on_copy',(6,0),1),('credit_on_copy',(5,2),1)]),
        ('cut',[('keep_temporary_Q',(2,2),True)]),
        ('empty_first',[('reissue',(5,0),1),('restore_A',(0,1,0),True),('hidden_command',(5,4),1),
                     ('final_negative',(5,5),True),('second_Q',(6,0),1),('lose_original',(0,1,4),0),
                     ('consume_both',(2,3),0),('invent_reply',(4,),examples['post']['A'][4])]),
        ('staged',[('rollback_on_read',(0,0,2),0),('staged_as_effect',(0,0,0),1)]),
        ('second_copy',[('drop_positive',(4,),silence),('change_token',(4,0,0,0),9002),
                   ('change_body',(4,1,5),608),('change_case',(4,1,2),308),
                   ('wrong_timestamp',(4,4),100),('change_receipt',(4,2),1000),
                   ('change_debit',(4,1,4),504),('wrong_balance',(4,3),400),
                   ('counterfeit_save',(1,1),3)])]:
        corrupt(label,examples[label]['A'],changes)
    need(set(hits)=={name+'/'+str(i) for name,n in dict(authorize_query=4,send_query=3,lose_query=2,
        read_status=6,cut_query=2,receive_frame=3).items() for i in range(n)},'decision coverage')
    return dict(result='P4_FIELDS_MATCH',distinct_inputs=len(seen),per_first_family=dict(counts),
        by_function_and_outcome=dict(hits),B_command_only=hits['read_status/3'],
        calls_sha256=proof.hexdigest(),mutations_rejected=sum(mutants.values()),
        probes=examples,controls=control_info,hidden_frames=len(hidden),hidden_receiver_states=len(hidden_locals))

if __name__=='__main__':
    need(sys.argv[1:] in ([],['--record']),'usage')
    summary=run()
    raw=(json.dumps(summary,ensure_ascii=False,indent=1,sort_keys=True)+'\n').encode()
    dest=HERE/'fields.json'
    if sys.argv[1:]:dest.write_bytes(raw)
    else:need(dest.read_bytes()==raw,'result mismatch')
    print(json.dumps({k:v for k,v in summary.items() if k not in ('probes','controls')}))
