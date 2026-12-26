"""Distinct planted examples. Read implementation expressions from A, B, A2 or the weak pilot."""
import sys, json,hashlib
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
from runtime import *
F=json.loads((ROOT/'model/fields.json').read_bytes())
def change(seq,i,n=None):
    out=list(seq)
    out[i]=n if n is not None else seq[i]+1
    return out
X2=ctx(change(data['x'],7,9002))
S=(2,1,410,H)
def view(step):
    a,(mode,k,b,row),held,e=step
    return dict(accepted=a,mode=mode,k=k,seen=b,durable=row[0],held=held[0],writes=e[0],send=e[1],post=e[2],grant=e[3])
def eq(actual,goal,label):
    need(json.dumps(actual)==json.dumps(goal),str(label))
def test(letter):
    f=load(letter)
    val=f['validate_reply']
    save=f['save_commit']
    idle=(0,0,0,False)
    w=(1,0,0,False)
    b=letter=='B'
    eq(f['initial'](),(False,L,ZERO,idle),'initial')
    def check_original():
        r=val(L,ZERO,X,D,V,True)
        eq(r,(True,L,H,idle),'positive validation')
        eq(save(r[1],r[2],X,D,True),(True,S,ZERO,w),'positive commit')
    check_original()
    cases={}
    def trial(key,x=X,d=D,v=V,signed=True,l=L,h=ZERO,commit=True,sx=None,sd=None,reset=False,at=None):
        check_original()
        a,write=dict((n,(a,c)) for n,a,c in data['expected'])[key]
        if b and key in ('wrong_Q','opposite_swap'):a=True
        checked=(True,x,d,v) if a else h
        before=val(l,h,x,d,v,signed) if key!='without_H' else (False,l,h,idle)
        eq(before,(a,l,checked,idle),key+' validate')
        pending=before
        if reset:
            pending=f['reopen'](before[1],before[2])
            eq(pending,(False,l,ZERO,idle),'clear')
        after=save(pending[1],pending[2],sx if sx is not None else x,sd if sd is not None else d,commit)
        expected_l=(2,1,410,checked) if write else l
        eq(after,(write,expected_l,ZERO,w if write else idle),key+' save')
        eq(f['reopen'](after[1],after[2]),(False,expected_l,ZERO,idle),key+' reopen')
        # A second attempt carrying the old slot cannot overwrite a durable result.
        if write:eq(save(expected_l,checked,checked[1],checked[2],True),(False,expected_l,ZERO,idle),key+' stale')
        cases[key]=dict(x=x,d=d,signed=signed,v=v,save_time_in_trace=at,transaction_ok=commit,
             reset=reset,after_validate=view(before),after_save=view(after),saved_exact=after[1][3]==checked if write else None)
        check_original()
    trial('proper')
    trial('wrong_Q',d=DX)
    trial('own_second',x=X2,d=DX)
    trial('opposite_swap',x=X2)
    trial('check_then_at_U',v=99,at=100)
    trial('validate_at_U',v=100)
    trial('signature_at_U',d=doc(change(data['d'],20,100)),v=100)
    trial('rollback',commit=False)
    trial('reopen_before_save',reset=True)
    trial('without_H')
    trial('replace_D',sd=doc(change(data['d'],27)))
    trial('change_case',sx=ctx(change(data['x'],1)))
    trial('change_revision',sx=ctx(change(data['x'],2)))
    trial('bad_origin',signed=False)
    trial('phase_1',v=60)
    trial('receipt_before_query',x=ctx(change(data['x'],12,25)))
    trial('receipt_after_query')
    trial('held_reject_preserves',d=DX,h=H,sd=D)
    trial('settled_repeat',l=S)
    trial('settled_other',l=S,d=DX)
    eq(list(cases),[x[0] for x in data['expected']],'coverage')
    substitutions=[]
    for family,base,values in [('x',data['x'],{11:13,12:29,13:20}),('d',data['d'],{17:30,18:21,19:20,20:19})]:
        for idx,name in enumerate(F[family]):
            check_original()
            value=change(base,idx,values.get(idx))
            x,d=(ctx(value),D) if family=='x' else (X,doc(value))
            yes=(family=='d' and name=='payload') or (name=='query' and b)
            r=val(L,ZERO,x,d,V,True)
            eq(r,(yes,L,(True,x,d,V) if yes else ZERO,idle),name+' receive')
            # Even a valid changed payload must not be substituted for the checked one.
            swapped=save(L,H,x,d,True)
            eq(swapped,(False,L,ZERO,idle),name+' between')
            staged=save(L,r[2],x,d,True)
            ok=family=='d' and name=='payload'
            eq(staged,(ok,(2,1,410,r[2]) if ok else L,ZERO,w if ok else idle),name+' staged')
            substitutions.append(dict(side=family,index=idx,field=name,was=base[idx],now=value[idx],validation=view(r),
                        save_after_substitution=view(swapped),save_after_own_check=view(staged)))
            check_original()
    # These variants pass all content rules independently. Only equality to the held pair can stop them.
    alternates=[]
    for k,x,d in [('new_query',X2,DX),('new_original',X,doc(change(change(data['d'],15),16))),
            ('new_revision',ctx(change(data['x'],2)),doc(change(data['d'],2))),
            ('new_case',ctx(change(data['x'],1)),doc(change(data['d'],1))),
            ('other_payload',X,doc(change(data['d'],27)))]:
        prev=val(L,ZERO,x,d,V,True)
        eq(prev,(True,L,(True,x,d,V),idle),k+' admission')
        eq(save(L,prev[2],x,d,True),(True,(2,1,410,prev[2]),ZERO,w),k+' self')
        eq(save(L,H,x,d,True),(False,L,ZERO,idle),k+' cross')
        eq(save(L,prev[2],X,D,True),(False,L,ZERO,idle),k+' reverse')
        alternates.append(dict(label=k,direct=True,cross=False,reverse=False))
        check_original()
    for loss in (f['reopen'](L,H),save(L,H,X,D,False)):
        eq(loss,(False,L,ZERO,idle),'lost')
        eq(val(loss[1],loss[2],X,D,99,True),(True,L,(True,X,D,99),idle),'retry in time')
        eq(val(loss[1],loss[2],X,D,100,True),(False,L,ZERO,idle),'too late')
    for bad in [(0,0,276,ZERO),(1,1,276,ZERO),(1,0,410,ZERO),(1,0,276,H),S]:
        eq(val(bad,ZERO,X,D,V,True),(False,bad,ZERO,idle),'bad phase')
        eq(save(bad,H,X,D,True),(False,bad,ZERO,idle),'bad phase save')
    for bad in [(False,X,D,V),(True,X,D,100)]:
        eq(save(L,bad,X,D,True),(False,L,ZERO,idle),'nonactive or late')
    swapped=(True,X,DX,V)
    eq(save(L,swapped,X,DX,True),(False,L,ZERO,idle),'bad binding held')
    eq(save(L,H,X,D,True),(True,S,ZERO,w),'H needs session provenance')
    return dict(cases=cases,swaps=substitutions,individually_valid=alternates,
       additional=dict(retries_after_loss=2,late_refusals=2,bad_local_states=5,forged_wrong_query_saved=False,
                       indistinguishable_copy_of_real_H_saved=True))
def main():
    report={k:test(k) for k in ('A','B','A2')}
    eq(report['A'],report['A2'],'restore')
    weak=parse((ROOT/'audit/pilot/weak.rt').read_text())
    eq(weak['save_commit'](L,(True,X,DX,V),X,DX,True),(True,(2,1,410,(True,X,DX,V)),ZERO,(1,0,0,False)),'weak example')
    path=Path(__file__).with_name('controls.json')
    raw=(json.dumps(report,sort_keys=True,ensure_ascii=False,indent=1)+'\n').encode()
    if sys.argv[1:]==['--record']:path.write_bytes(raw)
    else:need(raw==path.read_bytes(),'controls output')
    print(json.dumps(dict(cases_per_letter=20,swaps_per_letter=43,coherent_pairs_per_letter=5,
                 wrong_query_held=[report[k]['cases']['wrong_Q']['after_validate']['held'] for k in report],
                 wrong_query_writes=[report[k]['cases']['wrong_Q']['after_save']['writes'] for k in report])))
if __name__=='__main__':main()
