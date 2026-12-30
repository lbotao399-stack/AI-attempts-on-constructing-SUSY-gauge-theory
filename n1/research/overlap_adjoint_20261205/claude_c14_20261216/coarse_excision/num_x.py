# B_T window of residual_Za.md@6850532 Sec.1 (num0.py of c14/R1) with G_c replaced by the spectral excision (coarse_excision.md Sec.3-4).
# Changes to num0.py 'all constraints' mode: lambda-part x(1+thX); A_1 budget eps/8 -> eps/16 (and x(1+thX));
# delta-remainder x(1+thX); new constraint p_def <= p_req, p_req = (1/16) ell^6 thi^6 / (6 (1+1/thX)),
# p_def <= 48 P_sq(1/576) + 56 P_eps(1/1152);  tails = Thm 2.1(b),(c) of perimeter_lasso.md@6850532:112-113 form
# (conditional (G_0^+[ell]), sigma_G=1, K_0=0, beta->lam), F_2 bound 'num' 0.42 ell or 'rig' 24 G3 ell, V_1(square) < 4 G3 ell.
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
def scan(k2,thX,F2mode,excise,label):
    first=None; gaps=0; last=None
    for lb in np.concatenate([np.arange(30,60,0.05),np.arange(60,421,1.0)]):
        r=ok_at(lb,k2,thX,F2mode,excise)
        if r and first is None: first=(lb,r)
        if first and not r: gaps+=1; last=lb
    if first is None: print('%-60s none up to 420'%label); return
    lb,(l,a,p)=first
    print('%-60s log beta_0=%6.2f ell=3^%d a=%.2f p=%.2f  failures above: %d, last failure log beta=%s'%(label,lb,round(np.log(l)/np.log(3)),a,p,gaps,('%.2f'%last) if last else '-'))
scan(236193.3,0.01,'num',False,'reference: num0 all-constraints (G_c assumed)')
for k2 in [0.0,236193.3]:
    for thX in [0.01,0.1,1.0]:
        for F2m in ['num','rig']:
            scan(k2,thX,F2m,True,'excision, 2kw=%g, thX=%g, F2 %s'%(k2,thX,F2m))
# margins at selected points (2kw=236193.3, thX=0.01, F2 rig)
print('--- margins: log(preq/2) vs log(gauss part), log(remainder part)')
for lb in [35.6,37.75,38.4,40,50,80,150,400]:
    beta=np.exp(lb); lam=beta+236193.3; H=2**np.floor(np.log2(np.sqrt(beta)/np.log(beta)))
    r=ok_at(lb,236193.3,0.01,'rig')
    if not r: print('log beta=%.2f: no window'%lb); continue
    l,a,p=r; thi=min(beta**-0.5,1/(16*l)); lpreq=np.log(1/16)+6*np.log(l)+6*np.log(thi)-np.log(6*101)
    lg,lr=ltails(l,lam,p,24*G3*l)
    print('log beta=%6.2f ell=3^%d (2H+1=%.2e) p=%.2f: log(preq/2)=%.1f  log(gauss)=%.4g  log(rem)=%.1f  exponent_eps=lam*re^2/(6F2)=%.3e  exponent_sq=%.3e'%(
        lb,round(np.log(l)/np.log(3)),2*H+1,p,lpreq-np.log(2),lg,lr,
        lam*((1/1152)/2.07)**2/(6*24*G3*l),lam*(1/576)**2/(6*4*G3*l)))
# area-type (RM (1), proved, on E_RM) for the coarse-plaquette part only, C=c=1:
# density P(|1-U_sq|>s) <= (C/s^2)[(l^2/beta) e^{-c beta s^2/l^2} + l^4 sigma/beta], sigma=beta^{-1-1/440}; need 48*that <= preq/2
print('--- area route (RM (1), C=c=1), plaquette part only: smallest log beta with some ell=3^j<=2H, t=thi')
def area_ok(lb,C=1.0,c=1.0,thX=0.01):
    # log-space; beta = e^lb
    s=1/576; logsig=-(1+1/440)*lb
    log2H=np.floor((lb/2-np.log(lb))/np.log(2)); logH=log2H*np.log(2)
    jmax=int((np.log(2)+logH)/np.log(3)+1e-9)
    j=np.arange(1,jmax+1); ll=j*np.log(3)
    lthi=np.minimum(-lb/2,-np.log(16)-ll)
    lpreq=np.log(1/16)+6*ll+6*lthi-np.log(6*(1+1/thX))
    ex=np.exp(np.minimum(lb+2*np.log(s)-2*ll,700.0))
    t1=2*ll-lb-c*ex; t2=4*ll+logsig-lb
    logP=np.log(48*C/s**2)+np.logaddexp(t1,t2)
    ok=np.where(logP<=lpreq-np.log(2))[0]
    return (j[ok[0]]) if len(ok) else None
lo,hi=40.0,1e6
for _ in range(80):
    mid=(lo+hi)/2
    if area_ok(mid): hi=mid
    else: lo=mid
print('first log beta (bisection) = %.5g, ell=3^%d'%(hi,area_ok(hi)))
for lb in [1e3,5e3,1e4,1.5e4,1.8e4,2e4,2.5e4,3e4,1e5]:
    print('  log beta=%g: smallest admissible j = %s'%(lb,area_ok(lb)))
