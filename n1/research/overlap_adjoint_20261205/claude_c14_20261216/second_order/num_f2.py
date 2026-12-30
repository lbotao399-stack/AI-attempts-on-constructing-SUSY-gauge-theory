# lines 2-94 of n1/research/overlap_adjoint_20261205/claude_c14_20261216/defect_weyl/num_t2.py@c88547f copied verbatim (Z-window of coarse_excision 5.1 and (T2) of defect_weyl 5), then second_order.md 6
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
# ---------------- second_order.md 6 (new): fine S_1 constraints for routes R1 (first order, LMC 6), R2 (F2 + axial/IMS Pauli bound,
# closed ladder loops, (G_0^+)-type tails), R3 (F2 + Lemma G single-link box gauge, PB Lemma G minimal form with single links);
# Gaussian parts only; kappa_K shifts and beta^-p remainders not included [D]; per-mode weights by layer cake with max rho = 12.
import sys
G0=0.1549333902; c0=3-2*np.sqrt(2); Nf=24*9**4; KW=236193.3
def Lfix(f,L0=40.0,it=30):
    L=L0
    for _ in range(it): L=np.maximum(1.0,f(L))
    return L
def ell_S1(route,lb,l,t,ed,e1=0.25,e2=0.25):
    beta=np.exp(lb); lam=beta+KW; om=1-e1-e2; pre=8*l*l/om; ltg=np.log(ed/8)+4*np.log(t)
    C1=3.5/e1+1800*c0
    Lm=Lfix(lambda L: np.log(pre*C1*12*6*Nf*(12*L/lam+12/lam))-ltg); ym=12*Lm/lam
    lh=np.sqrt(ed/24320)*np.sqrt(beta/np.log(beta)); lt=np.sqrt(ed*om/256)/t
    if route==1:
        astar=60*np.sqrt((1+1/440)*np.log(beta)/beta); lmax=np.sqrt((ed/4)/(16*(4-2*np.sqrt(2))*astar))
        return min(lmax,lh), dict(l1=lmax,lh=lh,lt=lt)
    Lw=Lfix(lambda L: np.log(pre*(np.pi**2/8)*12*144*(48*np.sqrt(3*L/lam)+48*np.sqrt(3/lam)))-ltg); yw=48*np.sqrt(3*Lw/lam)
    H=2**np.floor(np.log2(np.sqrt(beta)/np.log(beta))); R=2*H+1
    if route==2:
        r=np.exp(np.linspace(0,np.log(R),60)); V1=8*G3*(12*r+2)
        La=Lfix(lambda L: np.log(pre*(2+8/e2)*12*768*(192*V1*L/lam+192*V1/lam))-ltg); ya=192*V1*La/lam
        Pv=np.pi**2*e2/r**2+(2+8/e2)*ya+np.pi**2/(8*r**2)*yw; i=int(np.argmin(Pv)); P=Pv[i]; ropt=r[i]
    else:
        LG=Lfix(lambda L: np.log(pre*(2+8/e2)*12*768*(192*G0*L/lam+192*G0/lam))-ltg); yG=192*G0*LG/lam
        P=np.pi**2*e2/R**2+(2+8/e2)*yG+np.pi**2/(8*R**2)*yw; ropt=R
    lP=np.sqrt(ed*om/(64*P)); lm=np.sqrt(ed*om/(64*C1*ym))
    return min(lP,lm,lh), dict(lP=lP,lm=lm,lh=lh,lt=lt,P=P,r=ropt,Lm=Lm)
def tdef2(l,lam,theta,thi):
    if not t2_ok(l,lam,thi,theta,1.0)[0]: return None
    lo,hi=np.log(thi)-80,np.log(thi)
    for _ in range(45):
        m=(lo+hi)/2
        if t2_ok(l,lam,np.exp(m),theta,1.0)[0]: hi=m
        else: lo=m
    return np.exp(hi)
def tS1(route,lb,l,ed,thi,e1=0.25,e2=0.25):
    # smallest t <= thi with ell <= ell_S1(t) and ell t <= (ed om/256)^{1/2}
    if l>ell_S1(route,lb,l,thi,ed,e1,e2)[0]: return None
    lo,hi=np.log(thi)-80,np.log(thi)
    for _ in range(45):
        m=(lo+hi)/2
        if l<=ell_S1(route,lb,l,np.exp(m),ed,e1,e2)[0]: hi=m
        else: lo=m
    return np.exp(hi)
mode=sys.argv[1]
E12=(float(sys.argv[5]),float(sys.argv[6])) if (mode=='tx' and len(sys.argv)>6) else (0.25,0.25)
if mode=='opt':
    route=int(sys.argv[2]); ed=float(sys.argv[3]); grid=[0.02,0.05,0.1,0.15,0.2,0.25,0.3,0.35,0.4,0.45]
    for lb in [38.4,40,50,60,80,100,150,200,300,400]:
        beta=np.exp(lb); th=beta**-0.5
        best=max((ell_S1(route,lb,3.0**14,th,ed,a,b)[0],a,b) for a in grid for b in grid if a+b<0.95)
        print('R%d ed=%.2f log beta=%5.1f: max ell_S1(beta^-1/2)=%.4g at (eta1,eta2)=(%.2f,%.2f); (eta1,eta2)=(.25,.25): %.4g'%(route,ed,lb,best[0],best[1],best[2],ell_S1(route,lb,3.0**14,th,ed)[0]))
if mode=='table':
    route=int(sys.argv[2])
    for lb in [38.4,40,50,60,80,150,400]:
        beta=np.exp(lb); lam=beta+KW; th=beta**-0.5
        for ed in [0.5,0.05]:
            ls,dd=ell_S1(route,lb,3.0**14,th,ed)
            s='R%d log beta=%5.1f ed=%.2f: ell_S1(t=beta^-1/2)=%.3e (log3 %.1f)'%(route,lb,ed,ls,np.log(ls)/np.log(3))
            s+=' '+' '.join('%s=%.3g'%(k,v) for k,v in dd.items())
            # coarse (T2) at t=beta^-1/2: smallest admissible ell=3^j (theta=10,30)
            for theta in [10.,30.]:
                jT=None
                for j in range(1,400):
                    l=3.0**j
                    if t2_ok(l,lam,th,theta,1.0)[0]: jT=j; break
                s+=' | th=%g: ell_T(beta^-1/2)=3^%s'%(theta,jT)
            print(s)
elif mode=='tx':
    # t_x = min over ell=3^j (Z-window ignored) of max(t_def(ell), t_S1(ell)) subject to ell t <= (ed om/256)^{1/2}; ratio to beta^-1/2
    route=int(sys.argv[2]); ed=float(sys.argv[3]); theta=float(sys.argv[4])
    for lb in [38.4,40,50,60,80,100,150,200,300,400]:
        beta=np.exp(lb); lam=beta+KW; best=None
        for j in range(1,int(0.5*lb/np.log(3))+3):
            l=3.0**j; thi=min(np.sqrt(ed*(1-sum(E12))/256)/l, 1.0/(16*l))
            a=tS1(route,lb,l,ed,thi,*E12)
            if a is None: continue
            b=tdef2(l,lam,theta,thi)
            if b is None: continue
            tx=max(a,b)
            if tx<=thi and (best is None or tx<best[0]): best=(tx,j,a,b)
        if best: print('R%d eta=%s ed=%.2f theta=%g log beta=%5.1f: t_x*beta^1/2=%.4g at ell=3^%d (t_S1*beta^1/2=%.3g, t_def*beta^1/2=%.3g)'%(route,E12,ed,theta,lb,best[0]*np.sqrt(beta),best[1],best[2]*np.sqrt(beta),best[3]*np.sqrt(beta)))
        else: print('R%d ed=%.2f theta=%g log beta=%5.1f: none'%(route,ed,theta,lb))
elif mode=='first':
    # first log beta with an (ell=3^j in the Z-window of coarse_excision 5.1, t < beta^-1/2) satisfying Z-window, (T2), S_1 constraints
    route=int(sys.argv[2]); ed=float(sys.argv[3]); theta=float(sys.argv[4]); lo_,hi_,st=float(sys.argv[5]),float(sys.argv[6]),float(sys.argv[7])
    first=None
    for lb in np.arange(lo_,hi_+1e-9,st):
        W,lam=window_l(lb); beta=np.exp(lb); th=0.999*beta**-0.5; hit=None
        for (l,tl,thi,p) in W:
            if tl>=th: continue
            if l>ell_S1(route,lb,l,th,ed)[0]: continue
            if l*th>np.sqrt(ed*0.5/256): continue
            if t2_ok(l,lam,th,theta,p)[0]: hit=(l,tl,thi); break
        if hit: first=(lb,hit); break
    if first:
        lb,(l,tl,thi)=first; beta=np.exp(lb); lam=beta+KW
        td=tdef2(l,lam,theta,thi); ts=tS1(route,lb,l,ed,thi)
        print('R%d ed=%.2f theta=%g: first log beta=%.2f, ell=3^%d, window [%.3g, 1) x beta^-1/2 (t_lam %.3g, t_def %.3g, t_S1 %.3g)'%(route,ed,theta,lb,round(np.log(l)/np.log(3)),max(tl,td,ts)*np.sqrt(beta),tl*np.sqrt(beta),td*np.sqrt(beta),ts*np.sqrt(beta)))
    else: print('R%d ed=%.2f theta=%g: no window below beta^-1/2 for log beta in [%g,%g]'%(route,ed,theta,lo_,hi_))
