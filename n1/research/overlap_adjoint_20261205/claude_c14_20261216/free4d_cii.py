# Free 4D symbols (Wilson kernel rho=1, half overlap D=(1+iK)^{-1}, K=-gamma.k(p)):
#   k(p)=sin p (S0-a)/b,  a=sum(1-cos p)-1, b=sum sin^2 p, S0=sqrt(a^2+b)   [S0+a=b/(S0-a)]
# Q at U=1: |q(p)|^2=prod sin^2(l p_mu/2)/(l^2 sin^2(p_mu/2)); aliases p_m=(P+2 pi m)/l.
# D_c^{-1}=s_l+i l^{-1}QKQ^*:  QKQ^*(P)=-gamma.B(P), B=sum_m |q(p_m)|^2 k(p_m);  Dhat=(1+i Kbar_c)^{-1}.
# Dbar(P)=(1+iK(P))^{-1};  Dflat(p)=(1+iK(p)/l)^{-1}.  Per-mode norms use |(al+i g.be)chi|^2=(al^2+|be|^2)|chi|^2.
import numpy as np, time
T0=time.time()
rng=np.random.default_rng(20261216)
def kvec(p):
    sp=np.sin(p); b=(sp**2).sum(-1); a=(1-np.cos(p)).sum(-1)-1.0; S0=np.sqrt(a*a+b)
    return sp*((S0-a)/b)[...,None]
def ab(v):  # D=(1+i K)^{-1}, K=-g.v -> D=(1+i g.v)/(1+|v|^2): alpha, beta
    n2=(v**2).sum(-1); return 1/(1+n2), v/(1+n2)[...,None]
def q2(p,l):
    num=np.sin(l*p/2)**2; den=(l*np.sin(p/2))**2
    return np.prod(np.where(den>1e-300,num/np.where(den>1e-300,den,1),1.0),-1)
def Bsum(P,l,chunk=None,blk=200000):  # memory: <= blk alias-points per step
    r=np.arange(l)-(l-1)//2
    m=np.stack(np.meshgrid(r,r,r,r,indexing='ij'),-1).reshape(-1,4).astype(float)
    B=np.zeros(P.shape); W=np.zeros(P.shape[0])
    ma=max(1,min(len(m),blk)); npc=max(1,blk//ma)
    for j in range(0,len(P),npc):
        for i in range(0,len(m),ma):
            pm=(P[j:j+npc,None,:]+2*np.pi*m[None,i:i+ma,:])/l
            w=q2(pm,l); B[j:j+npc]+=(w[...,None]*kvec(pm)).sum(1); W[j:j+npc]+=w.sum(1)
    return B,W
def sl(l): return (1+1/l)/2
sp=np.array([[1,0,0,0],[0,1,0,0],[1,1,0,0],[1,1,1,0],[1,1,1,1],[0,1,1,1],[2,1,0,0],[2,1,1,0],[2,1,1,1],[3,1,1,1]],float)
dirs=np.vstack([sp,rng.normal(size=(390,4))]); dirs/=np.linalg.norm(dirs,axis=1)[:,None]
print("# A. coarse symbols on rays P=r n (10 axis/diagonal + 390 random directions): sigma_o=|Dbar|, sigma_c=|D_c|, sigma_hat=|Dhat|")
print("#  l    r     max|sum w-1|  sig_o/(r/2)-1 [min,max]  sig_c/(r/2)-1 [min,max]  (sig_o/sig_c-1)/sig_c^2 [min,max]  (sig_o/sighat-1)/sighat^2 [min,max]  |Y|/sighat^3 max  angle(B,k(P)) max")
coef={}
for l in [3,9,27]:
    for r in [0.02,0.05,0.1,0.2,0.4]:
        P=r*dirs if l<27 else r*dirs[:110]
        B,W=Bsum(P,l)
        vo=kvec(P); vc=B/l
        ko=np.linalg.norm(vo,axis=1); kc=np.linalg.norm(vc,axis=1)
        so=1/np.sqrt(1+ko**2); sc=1/np.sqrt(sl(l)**2+kc**2); sh=1/np.sqrt(1+kc**2)
        ao,bo=ab(vo); ah,bh=ab(vc); Y=np.sqrt((ao-ah)**2+((bo-bh)**2).sum(1))
        cosang=(vo*vc).sum(1)/(ko*kc); ang=np.arccos(np.clip(cosang,-1,1))
        c1=(so/sc-1)/sc**2; c2=(so/sh-1)/sh**2
        coef[(l,r)]=(c1.min(),c1.max(),c2.min(),c2.max())
        print(f"{l:3d} {r:5.2f}  {np.abs(W-1).max():.1e}   [{(so/(r/2)-1).min():+.5f},{(so/(r/2)-1).max():+.5f}]   [{(sc/(r/2)-1).min():+.5f},{(sc/(r/2)-1).max():+.5f}]   [{c1.min():+.4f},{c1.max():+.4f}]   [{c2.min():+.4f},{c2.max():+.4f}]   {(Y/sh**3).max():.4f}   {ang.max():.2e}",flush=True)
print("# B. fine plane wave p=r n -> coarse P=l p: sigma(D)=s, sigma(Dflat)=s_flat, sigma(Dbar(lp))=s_bar;")
print("#    per-mode intertwining defect z=|Zflat psi| (Zflat=Dbar Q-Q Dflat), S1 per mode 1-|q|^2")
print("#  l    l*r   (s_flat/(l s)-1)/(l s)^2 [min,max]  (s_bar/s_flat-1)/s_flat^2 [min,max]  z/s_flat^3 [min,max]  (1-|q|^2)/(l s)^2 [min,max]")
for l in [3,9,27]:
    for lr in [0.02,0.05,0.1,0.2,0.4]:
        p=(lr/l)*dirs; vf=kvec(p); kf=np.linalg.norm(vf,axis=1); s=1/np.sqrt(1+kf**2)
        vfl=vf/l; sfl=1/np.sqrt(1+(vfl**2).sum(1))
        vb=kvec(l*p); sb=1/np.sqrt(1+(vb**2).sum(1))
        a1,b1=ab(vb); a2,b2=ab(vfl); Q2=q2(p,l)
        z=np.sqrt(Q2*((a1-a2)**2+((b1-b2)**2).sum(1)))
        e1=(sfl/(l*s)-1)/(l*s)**2; e2=(sb/sfl-1)/sfl**2; e3=z/sfl**3; e4=(1-Q2)/(l*s)**2
        print(f"{l:3d} {lr:5.2f}   [{e1.min():+.4f},{e1.max():+.4f}]   [{e2.min():+.4f},{e2.max():+.4f}]   [{e3.min():.4f},{e3.max():.4f}]   [{e4.min():.4f},{e4.max():.4f}]",flush=True)
# C. ball averages over the fine sublevel {s(p)<=t}: S1/k, |Zflat Pi|^2/(k (l t)^6)
def s_of(p): return 1/np.sqrt(1+(kvec(p)**2).sum(-1))
def rmax(w,t):
    lo=np.zeros(len(w)); hi=np.full(len(w),8*t)
    for _ in range(60):
        mid=(lo+hi)/2; f=s_of(mid[:,None]*w)<=t; lo=np.where(f,mid,lo); hi=np.where(f,hi,mid)
    return lo
wd=rng.normal(size=(20000,4)); wd/=np.linalg.norm(wd,axis=1)[:,None]
print("# C. averages over {s(p)<=t} (20000 rays x radii u^(1/4) r_max, weight r_max^4):  S1/k/(l t)^2,  |Zflat Pi|^2_HS/(k (l t)^6)")
for l in [3,9,27]:
    for lt in [0.05,0.1,0.2]:
        t=lt/l; rm=rmax(wd,t); u=rng.uniform(size=len(wd))**0.25; p=(rm*u)[:,None]*wd; wt=rm**4/np.mean(rm**4)
        Q2=q2(p,l); vf=kvec(p); vb=kvec(l*p); a1,b1=ab(vb); a2,b2=ab(vf/l)
        z2=Q2*((a1-a2)**2+((b1-b2)**2).sum(1))
        print(f"{l:3d} {lt:5.2f}  {np.mean(wt*(1-Q2))/lt**2:.4f}  {np.mean(wt*z2)/lt**6:.4f}",flush=True)
# D. grid counts (thermal: antiperiodic time) k(t)=#D(t) on N=l*Nb, #D_c(tau), #Dbar(tau) on Nb, tau=l t
def box(Nn,rad):
    R=int(np.ceil(rad*Nn/(2*np.pi)))+1; k=np.arange(-R,R+1)
    ks=np.stack(np.meshgrid(k,k,k,k,indexing='ij'),-1).reshape(-1,4).astype(float)
    ks[:,0]+=0.5; p=2*np.pi*ks/Nn; return p[np.linalg.norm(p,axis=1)<=rad]
print("# D. grid counts (12 x momenta).  rho+ = sup_{sig_c<=tau} sig_o/tau on rays (r<=0.4 table A)")
print("#  l   Nb   tau    #D(t=tau/l) #D_c(tau) #Dbar(tau) #Dbar(tau(1+c+ tau^2)) #Dbar(t_flat)")
for l,Nb in [(3,54),(3,162),(9,54)]:
    for tau in [0.1,0.15,0.2]:
        rad=2.6*tau
        P=box(Nb,rad); B,_=Bsum(P,l)
        kc=np.linalg.norm(B/l,axis=1); sc=1/np.sqrt(sl(l)**2+kc**2); so=s_of(P)
        p=box(l*Nb,rad/l); sf=s_of(p); t=tau/l
        cplus=max(v[1] for (ll,rr),v in coef.items() if ll==l and rr<=0.4)
        tfl=l*t/np.sqrt(1+(l*l-1)*t*t)
        n_f=12*np.count_nonzero(sf<=t); n_c=12*np.count_nonzero(sc<=tau); n_o=12*np.count_nonzero(so<=tau)
        n_o2=12*np.count_nonzero(so<=tau*(1+cplus*tau**2)); n_o3=12*np.count_nonzero(so<=tfl)
        print(f"{l:3d} {Nb:4d} {tau:5.2f}  {n_f:8d} {n_c:8d} {n_o:8d} {n_o2:8d} {n_o3:8d}",flush=True)
# E. leading coefficient: |B/l|^2-|k(P)|^2 = (4/3)(1-l^{-2})(1-sum n^4) + O(|P|^2)  [numerical check]
print("# E. |B/l|^2-|k(P)|^2 vs (4/3)(1-l^-2)(1-sum n^4): max residual, residual/r^2 (400 directions)")
for l in [3,9,27]:
    for r in [0.01,0.05]:
        dd=dirs if l<27 else dirs[:110]
        P=r*dd; B,_=Bsum(P,l); res=((B/l)**2).sum(1)-(kvec(P)**2).sum(1)-4/3*(1-l**-2)*(1-(dd**4).sum(1))
        print(f"{l:3d} {r:5.2f}  {np.abs(res).max():.3e}  {np.abs(res).max()/r**2:.4f}",flush=True)
# F. single-direction constants: |a_l| <= ((l^2-l)/2)|1-e^{i th}|^2 (analytic), C_b(l)=sup|sin l th - l sin th|/(l^2|1-e^{i th}|^2)
th=np.linspace(1e-3,np.pi,2000001)
print("# F.  l   sup|a_l|/|1-e^{ith}|^2 / ((l^2-l)/2)   C_b(l)")
for l in [3,9,27,81]:
    den=4*np.sin(th/2)**2; a=(1-np.cos(l*th))-l*(1-np.cos(th)); b=np.sin(l*th)-l*np.sin(th)
    print(f"{l:5d}   {np.max(np.abs(a)/den)/((l*l-l)/2):.6f}   {np.max(np.abs(b)/den)/l**2:.6f}")
print(f"   [{time.time()-T0:.1f}s]")
