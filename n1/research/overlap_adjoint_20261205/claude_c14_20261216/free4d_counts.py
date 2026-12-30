# Free 4D thermal overlap (Wilson kernel rho=1): fine count 12#{p: s(p)<=t} on N^4
# vs coarse count 12#{P: s(P)<=l t} on (N/l)^4; continuum-ray integration (N->inf) and exact grid.
import numpy as np, sys
rng=np.random.default_rng(1)
def s2(p):  # p (...,4) -> v=s^2 of half overlap D=(1+X/|X|)/2, X=i g.sin p + (sum(1-cos p)-1)
    sp2=(np.sin(p)**2).sum(-1); m=(1-np.cos(p)).sum(-1)-1.0
    return 0.5*(1+m/np.sqrt(sp2+m*m))
def rmax(w,t):  # radius on ray w with s(r w)=t (bisection; s increasing on small ball)
    lo=np.zeros(len(w)); hi=np.full(len(w),8*t)
    for _ in range(60):
        mid=(lo+hi)/2; f=s2(mid[:,None]*w)<=t*t; lo=np.where(f,mid,lo); hi=np.where(f,hi,mid)
    return lo
M=200000; w=rng.normal(size=(M,4)); w/=np.linalg.norm(w,axis=1)[:,None]
def cont(t): # (count/V)/(t^4) continuum: 12*(2pi^2)/(2pi)^4 * <r^4>/4 / t^4
    r=rmax(w,t); return 12*2*np.pi**2/(2*np.pi)**4*np.mean(r**4)/4/t**4
print("6/pi^2 =",6/np.pi**2)
print("t    fine/(Vt^4)   rel.dev")
for t in [0.005,0.01,0.02,0.04,0.08,0.16]:
    c=cont(t); print(f"{t:6.3f} {c:.6f} {c/(6/np.pi**2)-1:+.5f}  (dev/t^2={(c/(6/np.pi**2)-1)/t**2:+.3f})")
print("l, t, coarse/fine-1, /(l t)^2")
for l in [3,9,27]:
    for t in [0.002,0.005,0.01]:
        if l*t>0.3: continue
        cf=cont(t); cc=cont(l*t)
        print(l,t,f"{cc/cf-1:+.5f}",f"{(cc/cf-1)/(l*t)**2:+.3f}")
# exact grid check at moderate N, thermal (antiperiodic time)
def grid_count(N,t):
    R=int(np.ceil(2.2*t*N/(2*np.pi)))+2
    k=np.arange(-R,R+1); ks=np.stack(np.meshgrid(k,k,k,k,indexing='ij'),-1).reshape(-1,4).astype(float)
    p=2*np.pi*ks/N; p[:,0]=2*np.pi*(ks[:,0]+0.5)/N
    return 12*np.count_nonzero(s2(p)<=t*t)
for N,l in [(486,3),(486,9)]:
    for t in [0.03,0.05]:
        nf=grid_count(N,t); nc=grid_count(N//l,l*t)
        print("grid N",N,"l",l,"t",t,"fine",nf,"coarse",nc,f"fine/(6/pi^2 Vt^4)={nf/(6/np.pi**2*N**4*t**4):.4f}",f"coarse/fine-1={nc/nf-1:+.4f}")
