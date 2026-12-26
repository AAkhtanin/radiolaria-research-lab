from product import *

def evidence(g):
    # Prefix choices only. Validate every concrete step and returned facts on the reconstructed graph.
    partial=BASE[:4]
    q=['reopen','lookup_authorized','send_query']
    paths={
      'before_send':['release_commit','reopen'],
      'after_send':['release_commit','send','reopen'],
      'credit_loss':['release_commit','send','lose_credit','reopen'],
      'owner_rollback':partial+['rollback'],
      'query_cut':['release_commit','send','reopen','lookup_authorized','reopen'],
      'query_loss':BASE[:-1]+['lose_query'],
      'reply_loss':BASE+['lose_reply'],
      'delay':BASE+['pickup',V,S],
      'late':BASE+['pickup','deadline','late_reject'],
      'late_save':BASE+[V,'pickup','deadline',S],
      'late_crash':BASE+[V,'pickup','deadline','reopen'],
      'late_rollback':BASE+[V,'pickup','deadline','save_rollback_and_discard'],
      'staged_then_credit_lost':['release_commit','send_with_duplicate','deliver_credit','bank_approves_and_stages','lose_credit','bank_commit'],
      'credit_second_after_rollback':['release_commit','send_with_duplicate','deliver_credit','bank_approves_and_stages','rollback',
          'deliver_credit','bank_approves_and_stages','bank_commit'],
      'credit_second_after_commit':['release_commit','send_with_duplicate','deliver_credit','bank_approves_and_stages','bank_commit',
          'deliver_credit','same_body_replay'],
      'absent_pending':['release_commit','send']+q+['no_original_evidence','deliver_credit','bank_approves_and_stages','bank_commit'],
      'read_again_after_reopen':BASE+[V,S,'reopen','inspect','reopen'],
    }
    if g.profile=='duplicate':
        paths['absent_then_spare']=['release_commit','send','reopen','lookup_authorized','send_query_with_duplicate',
             'no_original_evidence','deliver_credit','bank_approves_and_stages','bank_commit','read_original',V,S]
    results={}
    for name,path in paths.items():
        i=0
        sums=[0]*6
        posted=False
        copies=Counter()
        for e in path:
            i,z=g.edges[i][e]
            if e=='no_original_evidence':
                need(not z[8] and z[13]==EMPTY and not z[6] and g.s[i].buyer.case=='P','false negative')
            if e=='bank_commit':
                need(not posted,'duplicate')
                posted=True
            if e in ('send','send_with_duplicate'):copies['original']+=1+int(e!='send')
            if e in ('send_query','send_query_with_duplicate'):copies['Q']+=1+int(e!='send_query')
            sums=[x+y for x,y in zip(sums,(*z[:5],z[10]))]
        b=g.s[i].buyer
        success=name in ('read_again_after_reopen','delay','late_save','absent_then_spare')
        need(success==bool(sums[5])==(b.case=='S'),'outcome '+name)
        need(sums[2]==int(posted) and sum(sums)<=6 and max(sums)<=1,'control counters')
        if name=='before_send':need('send' not in g.edges[i] and sums[1]==0,'cut')
        if name=='after_send':need('deliver_credit' in g.edges[i] and sums[1]==1,'channel survives')
        if name=='query_cut':need('send_query' not in g.edges[i] and sums[3:5]==[1,0],'query cut')
        if name in ('late','late_crash','late_rollback'):need(not b.held[0] and S not in g.edges[i],'late')
        if name.startswith('credit_second'):
            need(sums[1:3]==[1,1] and copies['original']==2,'duplicate credit')
        results[name]=dict(path=path,end=i,counts=sums,packets=copies,case=b.case)
    return results
