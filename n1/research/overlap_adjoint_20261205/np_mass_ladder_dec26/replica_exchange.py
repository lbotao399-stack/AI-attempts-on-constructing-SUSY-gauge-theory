"""3-replica finite 4^4 determinant exchange; transient diagnostic, not equilibrium."""
import argparse,json,itertools,time,math
import numpy as np
from threadpoolctl import threadpool_limits
import ladder as L
import bridge as B
MASSES=np.array([.2,.4,.8])
def load(path,idx,tag,g):
    with np.load(path,allow_pickle=False) as f:
        assert all(not f[k].dtype.hasobject for k in f.files)
        U,V,A=f['U'][idx].copy(),f['Vaux'][idx].copy(),f['Aev'][idx].copy()
    assert np.all(np.isfinite(A)) and A.min()>.0 and A.max()<=1
    P=g.all_faces(U); logs=np.array([B.logplaquette(p,v,6.) for p,v in zip(P,V)])
    assert np.all(np.isfinite(logs))
    return dict(U=U,V=V,A=A,P=P,logs=logs,tag=tag)
def pfmat(st):
    return np.array([[L.logpf(s['A'],m) for s in st] for m in MASSES])
def snapshot(st):
    return dict(U=np.array([s['U'] for s in st]),Vaux=np.array([s['V'] for s in st]),Aev=np.array([s['A'] for s in st]),tags=np.array([s['tag'] for s in st]))
def mark(st,g):
    return dict(tags=[s['tag'] for s in st],adjoint=[L.adj(g,s['U']) for s in st],min_A=[float(s['A'].min()) for s in st],lnpf=pfmat(st).tolist())
def save(path,history,seed):
    np.savez_compressed(path,**{k:np.array([a[k] for a in history]) for k in history[0]},masses=MASSES,shape=np.array([4]*4),beta=np.array([6.]),seed=np.array([seed]))
def weights(st):
    perms=list(itertools.permutations(range(3)));F=pfmat(st)
    log=np.array([sum(F[i,p[i]] for i in range(3)) for p in perms]); w=np.exp(log-log.max());return perms,w/w.sum()
def main():
    ap=argparse.ArgumentParser();ap.add_argument('--seed',type=int,default=774821);ap.add_argument('--passes',type=int,default=1);ap.add_argument('--steps',type=int,default=800);ap.add_argument('--swaps',type=int,default=24);ap.add_argument('--threads',type=int,default=2);a=ap.parse_args()
    t=time.monotonic();g=B.Geometry((4,)*4);rng=np.random.default_rng(a.seed)
    st=[load('ladder_36102.npz',-1,0,g),load('ladder_91304.npz',-1,1,g),load('ladder_36104.npz',0,2,g)]
    history=[]
    def emit(event,**x):
        history.append(snapshot(st))
        print(json.dumps(dict(event=event,elapsed=time.monotonic()-t,**x,**mark(st,g))),flush=True)
        if event in ('init','local'):save('exchange_'+str(a.seed)+'.npz',history,a.seed)
    emit('init')
    for phase in range(a.passes+1):
        # Fixed random scan: independently select pair each trial, symmetric proposal. 
        for j in range(a.swaps):
            i=int(rng.integers(2));k=i+1;F=pfmat(st)
            logratio=F[i,k]+F[k,i]-F[i,i]-F[k,k]
            u=float(np.log(rng.uniform()));ac=bool(u<logratio)
            if ac:st[i],st[k]=st[k],st[i]
            emit('swap',phase=phase,pair=[i,k],logratio=float(logratio),logu=u,accepted=ac)
        if phase==a.passes:break
        pp,ww=weights(st);choice=int(rng.choice(len(pp),p=ww));p=pp[choice];st=[st[k] for k in p]
        emit('permutation_heatbath',phase=phase,probabilities=ww.tolist(),permutation=p)
        for slot in range(3):
            x=st[slot];m=MASSES[slot]
            u,v,p,ll,ac,tr,axisac,axistr=B.gauge_block(g,x['U'],x['V'],x['P'],x['logs'],rng,6.,a.steps,.02,.10,'distributed')
            with threadpool_limits(limits=a.threads):A,gap,index=L.spectrum(g,u)
            assert gap>1/np.sqrt(2)-1e-10
            logratio=L.logpf(A,m)-L.logpf(x['A'],m);logu=float(np.log(rng.uniform()));ok=bool(logu<logratio)
            if ok:st[slot]=dict(U=u,V=v,P=p,logs=ll,A=A,tag=x['tag'])
            emit('local',phase=phase,slot=slot,logratio=float(logratio),logu=logu,accepted=ok,H_gap=gap,index=index,axis_accept=axisac,axis_trial=axistr,local_accept=ac,local_trial=tr)
    save('exchange_'+str(a.seed)+'.npz',history,a.seed)
if __name__=='__main__':main()
