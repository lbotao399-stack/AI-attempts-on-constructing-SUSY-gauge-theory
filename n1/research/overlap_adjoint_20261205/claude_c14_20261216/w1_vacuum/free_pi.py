# Free thermal adjoint half overlap: W1 <-> marked-quartet Wegner (P^(1)) check. Single thread.
import os
os.environ["OMP_NUM_THREADS"]="1"; os.environ["OPENBLAS_NUM_THREADS"]="1"; os.environ["VECLIB_MAXIMUM_THREADS"]="1"
import numpy as np, sys, time
t0=time.time()
def v_free(p):
    s2=np.sum(np.sin(p)**2,axis=-1); b=np.sum(1-np.cos(p),axis=-1)
    w=np.sqrt(s2+(b-1)**2); return 0.5*(1+(b-1)/w)
def spectrum(N):
    k=2*np.pi*np.arange(N)/N; k0=2*np.pi*(np.arange(N)+0.5)/N
    P=np.stack(np.meshgrid(k,k,k,indexing='ij'),-1).reshape(-1,3)
    lows=[]; Wsum=0.0
    for q0 in k0:
        p=np.concatenate([P,np.full((P.shape[0],1),q0)],1)
        v=v_free(p); w=(1-v)/v; Wsum+=3*np.sum(w); lows.append(v[v<=0.05])
    return np.sort(np.concatenate(lows)), Wsum, N**4
for N,beta in [(48,20.0),(64,20.0),(64,40.0),(96,40.0)]:
    vs,Wsum,V=spectrum(N)
    vs=vs[vs<=1/beta]
    n=3*np.arange(1,len(vs)+1)/V                 # n(eps) at eps=vs[i]
    Yeps=np.cumsum(3*(1-vs)/vs)/V                # E Y_eps (free: deterministic)
    pi=Yeps/(Wsum/V)                             # P^(1)(0<v_mark<=eps) = Y_eps/(Y+A)
    # exact inequalities: n <= eps/(1-eps) Y_eps ; Y_eps <= 2 sup(n/eps^2) eps
    c1=np.max(n/vs**2)
    print(f"N={N} beta={beta} V={V} #Lo={len(vs)} alpha+Y={Wsum/V:.5f}")
    print(f"  sup n/eps^2={c1:.4f}  sup Y_eps/eps={np.max(Yeps/vs):.4f} (<= 2 sup n/eps^2 = {2*c1:.4f})")
    print(f"  sup pi/eps={np.max(pi/vs):.4f}  pi(1/beta)*beta={pi[-1]*beta:.4f}  3/(pi^2 (alpha+Y))={3/(np.pi**2*Wsum/V):.4f}")
    print(f"  check n <= eps/(1-eps) Y_eps: max ratio={np.max(n/(vs/(1-vs)*Yeps)):.4f}")
    print(f"  IR: N^2 v_min={vs[0]*N*N:.4f}  pi(v_min)/v_min={pi[0]/vs[0]:.4f}  n(v_min)/v_min^2={n[0]/vs[0]**2:.4f}")
    sys.stdout.flush()
print(f"time {time.time()-t0:.1f}s")
