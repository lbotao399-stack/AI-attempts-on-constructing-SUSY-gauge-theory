# lines 6-51 of n1/research/overlap_adjoint_20261205/claude_c14_20261216/coarse_excision/num_x.py@cbad04e copied verbatim (window constraints of coarse_excision.md 5.1), then the (T2) constraint of defect_weyl.md
import numpy as np, functools
print=functools.partial(print,flush=True)
G3=0.2527310099; vmax=2.41; f1=1.4293; S2=0.25; CT=2**1.5/np.e
def tails(l,lam,p,F2):
    K=24*p*G3; kap=K*np.log(lam)/lam
    nq=4*l; Lq=np.ceil(np.log2(nq))+1; n=10*l; Ln=np.ceil(np.log2(n))+1
    rq=1/576-2*kap*nq*Lq; re=(1/1152)/2.07-2*kap*n*Ln
    if rq<=0 or re<=0: return np.inf,np.inf
    gq=6*np.exp(-lam*rq**2/(6*4*G3*l)); remq=12*nq*np.exp(-p*np.log(lam))
    ge=6*np.exp(-lam*re**2/(6*F2)); reme=12*n*l**4*np.exp(-p*np.log(lam))
    return 48*gq+56*ge, 48*remq+56*reme
def ltails(l,lam,p,F2):
    # log of Gaussian part and of remainder part of p_def (remainder bounded by (48*48+56*120) l^5 lam^-p, l>=3)
    K=24*p*G3; kap=K*np.log(lam)/lam
    nq=4*l; Lq=np.ceil(np.log2(nq))+1; n=10*l; Ln=np.ceil(np.log2(n))+1
    rq=1/576-2*kap*nq*Lq; re=(1/1152)/2.07-2*kap*n*Ln
    if rq<=0 or re<=0: return np.inf,np.inf
    lg=np.logaddexp(np.log(48*6)-lam*rq**2/(6*4*G3*l), np.log(56*6)-lam*re**2/(6*F2))
    lr=np.log(48*48+56*120)+5*np.log(l)-p*np.log(lam)
    return lg,lr
def ok_at(lb,k2,thX,F2mode,excise=True,theta=1.0):
    beta=np.exp(lb); lam=beta+k2
    H=2**np.floor(np.log2(np.sqrt(beta)/np.log(beta))) if np.sqrt(beta)/np.log(beta)>=1 else 0
    lmax=2*H+1
    if lmax<3: return None
    res=[]
    for l in 3.0**np.arange(1,int(np.log(lmax)/np.log(3)+1e-9)+1):
        thi=min(beta**-0.5,1/(16*l))
        KA=98304*vmax*S2*CT*(1+theta)
        bud=16 if excise else 8; tx=(1+thX) if excise else 1.0
        a=max(0.0,np.log(bud*KA*tx)-np.log(lam)-5*np.log(l)-6*np.log(thi))
        tl2=tx*2*(1+theta)*65536*f1*S2*a/(l*lam)
        if not tl2<thi**2: continue
        p=max(1.0,(np.log(4.72e7*S2*(bud/8)*tx)-5*np.log(l)-6*np.log(thi))/np.log(lam))
        if excise:
            lpreq=np.log(1/16)+6*np.log(l)+6*np.log(thi)-np.log(6*(1+1/thX))
            F2=0.42*l if F2mode=='num' else 24*G3*l
            # smallest p (>= window p) with remainders <= preq/2  (remainder <= (48*48 + 56*120) l^5 lam^-p)
            pX=(np.log(2*(48*48+56*120))+5*np.log(l)-lpreq)/np.log(lam)
            p=max(p,pX); lg,lr=ltails(l,lam,p,F2)
            if not (lg<=lpreq-np.log(2) and lr<=lpreq-np.log(2)+1e-9): continue
        K=24*p*G3; n=10*l; Ln=np.ceil(np.log2(n))+1
        if 40*K*np.log(lam)*l*Ln**2>lam: continue
        if lam**2*thi**2<2*3.2768e6*S2*(1+1/theta)*tx*K**2*np.log(lam)**2*Ln**2: continue
        res.append((l,a,p))
    return min(res) if res else None
# ---- (T2): 576 * P_0(||1-Ubar_p|| > theta tau^2/144) <= epsT * tau^4,  tau = tau_1 = 2 ell t  (delta->0, eta=1)
# tail (G_0^+[ell]) form, coarse_excision.md@cbad04e:121: P(||1-U_p|| > r + 2 kap_K n_q L_q) <= 6 e^{-lam r^2/(6*4G3*ell)} + 12 n_q lam^{-p}
def logT2(l,lam,t,theta,p):
    tau=2*l*t; K=24*p*G3; kap=K*np.log(lam)/lam; nq=4*l; Lq=np.ceil(np.log2(nq))+1
    r=theta*tau**2/144-2*kap*nq*Lq
    if r<=0: return np.inf,np.inf,tau
    lg=np.log(576*6)-lam*r**2/(6*4*G3*l); lr=np.log(576*12*nq)-p*np.log(lam)
    return lg,lr,tau
def t2_ok(l,lam,t,theta,p,epsT=1.0):
    tau=2*l*t; pT=(np.log(2*576*12*4*l)-np.log(epsT*tau**4/2))/np.log(lam); pp=max(p,pT)
    lg,lr,_=logT2(l,lam,t,theta,pp)
    # range and delta-remainder of the window rechecked with the raised p (as coarse_excision 5.1 does for p_X); thi=t_hi of this ell
    K=24*pp*G3; n=10*l; Ln=np.ceil(np.log2(n))+1; thi=min((lam-236193.3)**-0.5,1/(16*l))
    rng_ok=40*K*np.log(lam)*l*Ln**2<=lam and lam**2*thi**2>=2*3.2768e6*S2*2*1.01*K**2*np.log(lam)**2*Ln**2
    return (lg<=np.log(epsT*tau**4/2)) and (lr<=np.log(epsT*tau**4/2)+1e-9) and rng_ok, pp
def window_l(lb,thX=0.01,F2mode='rig'):
    # all ell admitted by ok_at (excision): re-run its loop, return list of (ell,t_lam,thi,p)
    beta=np.exp(lb); lam=beta+236193.3; theta=1.0
    H=2**np.floor(np.log2(np.sqrt(beta)/np.log(beta))) if np.sqrt(beta)/np.log(beta)>=1 else 0
    lmax=2*H+1; out=[]
    if lmax<3: return out,lam
    for l in 3.0**np.arange(1,int(np.log(lmax)/np.log(3)+1e-9)+1):
        thi=min(beta**-0.5,1/(16*l)); KA=98304*vmax*S2*CT*(1+theta); bud=16; tx=1+thX
        a=max(0.0,np.log(bud*KA*tx)-np.log(lam)-5*np.log(l)-6*np.log(thi))
        tl2=tx*2*(1+theta)*65536*f1*S2*a/(l*lam)
        if not tl2<thi**2: continue
        p=max(1.0,(np.log(4.72e7*S2*(bud/8)*tx)-5*np.log(l)-6*np.log(thi))/np.log(lam))
        lpreq=np.log(1/16)+6*np.log(l)+6*np.log(thi)-np.log(6*(1+1/thX)); F2=24*G3*l
        pX=(np.log(2*(48*48+56*120))+5*np.log(l)-lpreq)/np.log(lam); p=max(p,pX); lg,lr=ltails(l,lam,p,F2)
        if not (lg<=lpreq-np.log(2) and lr<=lpreq-np.log(2)+1e-9): continue
        K=24*p*G3; n=10*l; Ln=np.ceil(np.log2(n))+1
        if 40*K*np.log(lam)*l*Ln**2>lam: continue
        if lam**2*thi**2<2*3.2768e6*S2*(1+1/theta)*tx*K**2*np.log(lam)**2*Ln**2: continue
        out.append((l,np.sqrt(tl2),thi,p))
    return out,lam
def tdef(l,lam,thi,theta,p):
    # smallest t in (0,thi] with (T2) (bisection in log t; (T2) monotone in t for fixed p-rule checked on grid)
    if not t2_ok(l,lam,thi,theta,p)[0]: return None
    lo,hi=np.log(thi)-60,np.log(thi)
    for _ in range(100):
        m=(lo+hi)/2
        if t2_ok(l,lam,np.exp(m),theta,p)[0]: hi=m
        else: lo=m
    td=np.exp(hi)
    grid=np.exp(np.linspace(np.log(td)*0.999999+np.log(thi)*1e-6,np.log(thi),400))
    if not all(t2_ok(l,lam,t,theta,p)[0] for t in grid): print('  NONMONOTONE at ell=%g'%l)
    return td
print('(T2) on the coarse_excision 5.1 window (2kw=236193.3, thX=0.01, rigorous F2), epsT=1, tau=2 ell t')
for theta in [3.0,10.0,30.0]:
    first=None
    for lb in np.concatenate([np.arange(30,60,0.05),np.arange(60,421,1.0)]):
        W,lam=window_l(lb)
        good=[(l,tl,thi,p) for (l,tl,thi,p) in W if t2_ok(l,lam,thi,theta,p)[0]]
        if good and first is None: first=lb; break
    print('theta=%g: Cbar_W = 5.03(14+theta)^2 = %.0f; first log beta with window AND (T2) at t_hi: %s'%(theta,5.03*(14+theta)**2,('%.2f'%first) if first else 'none <=420'))
print('per (log beta, ell): window [t_lam, t_hi]; t_def(theta) = smallest t with (T2); ratios to t_hi; p used')
for lb in [38.4,40,45,50,60,80,150,400]:
    W,lam=window_l(lb)
    if not W: print('log beta=%g: no window'%lb); continue
    for (l,tl,thi,p) in W[:1]+W[-1:]:
        s='log beta=%6.2f ell=3^%d (window ells 3^%d..3^%d) t_hi=%.3e t_lam/t_hi=%.3g'%(lb,round(np.log(l)/np.log(3)),round(np.log(W[0][0])/np.log(3)),round(np.log(W[-1][0])/np.log(3)),thi,tl/thi)
        for theta in [3.0,10.0,30.0]:
            td=tdef(l,lam,thi,theta,p); s+=' | th=%g: '%theta+(('t_def/t_hi=%.3g p=%.2f'%(td/thi,t2_ok(l,lam,td,theta,p)[1])) if td else 'fails at t_hi')
        print(s)
# asymptotic form: exponent lam theta^2 16 ell^3 t^4/(144^2*6*4*G3) at ell = largest window ell, t=t_hi
print('exponent lam*(theta tau^2/144)^2/(24 G3 ell) at t_hi, largest window ell, theta=10:')
for lb in [38.4,40,50,80,150]:
    W,lam=window_l(lb)
    if W:
        l,tl,thi,p=W[-1]; tau=2*l*thi; print('  log beta=%g ell=3^%d tau_1=%.3e exponent=%.3e  needed log(2*576*6/tau^4)=%.1f'%(lb,round(np.log(l)/np.log(3)),tau,lam*(10*tau**2/144)**2/(24*G3*l),np.log(2*576*6/tau**4)))
