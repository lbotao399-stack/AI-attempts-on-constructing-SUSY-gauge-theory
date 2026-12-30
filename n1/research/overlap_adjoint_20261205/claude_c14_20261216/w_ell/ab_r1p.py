# ab.py of floor_Ab@d62a1ef with the defect constant 6 -> DEFC (Theorem A excision defect added); nothing else changed
# lines 1-173 of box_gauge/num_bg.py@81f7bf0 copied verbatim below; new code after line 174
# lines 2-94 of n1/research/overlap_adjoint_20261205/claude_c14_20261216/defect_weyl/num_t2.py@c88547f copied verbatim (Z-window of coarse_excision 5.1 and (T2) of defect_weyl 5), then second_order.md 6
import numpy as np, functools
DEFC=6+12*2**-0.5/4  # residual_R1p.md: CE Z1_X defect 6 + Theorem A defect (mu_1/4)*12, mu_1 = 2^-1/2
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
            lpreq=np.log(1/16)+6*np.log(l)+6*np.log(thi)-np.log(DEFC*(1+1/thX))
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
        lpreq=np.log(1/16)+6*np.log(l)+6*np.log(thi)-np.log(DEFC*(1+1/thX)); F2=24*G3*l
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
# ---------------- box_gauge.md: generalised a_r tail  P(a_r^2 > y) <= PREF e^{-lam y/(192 v)}  (R3: PREF = 768, v = G(0))
ROUTES = {}
def ell_S1g(rt, lb, l, t, ed, e1=0.25, e2=0.25):
    PREF, v = ROUTES[rt]
    beta=np.exp(lb); lam=beta+KW; om=1-e1-e2; pre=8*l*l/om; ltg=np.log(ed/8)+4*np.log(t)
    C1=3.5/e1+1800*c0
    Lm=Lfix(lambda L: np.log(pre*C1*12*6*Nf*(12*L/lam+12/lam))-ltg); ym=12*Lm/lam
    lh=np.sqrt(ed/24320)*np.sqrt(beta/np.log(beta)); lt=np.sqrt(ed*om/256)/t
    Lw=Lfix(lambda L: np.log(pre*(np.pi**2/8)*12*144*(48*np.sqrt(3*L/lam)+48*np.sqrt(3/lam)))-ltg); yw=48*np.sqrt(3*Lw/lam)
    H=2**np.floor(np.log2(np.sqrt(beta)/np.log(beta))); R=2*H+1
    La=Lfix(lambda L: np.log(pre*(2+8/e2)*12*PREF*(192*v*L/lam+192*v/lam))-ltg); ya=192*v*La/lam
    P=np.pi**2*e2/R**2+(2+8/e2)*ya+np.pi**2/(8*R**2)*yw
    lP=np.sqrt(ed*om/(64*P)); lm=np.sqrt(ed*om/(64*C1*ym))
    return min(lP,lm,lh), dict(lP=lP,lm=lm,lh=lh,La=La)
def tS1g(rt,lb,l,ed,thi):
    if l>ell_S1g(rt,lb,l,thi,ed)[0]: return None
    lo,hi=np.log(thi)-80,np.log(thi)
    for _ in range(45):
        m=(lo+hi)/2
        if l<=ell_S1g(rt,lb,l,np.exp(m),ed)[0]: hi=m
        else: lo=m
    return np.exp(hi)
def first_g(rt,ed,theta,lo_,hi_,st):
    for lb in np.arange(lo_,hi_+1e-9,st):
        W,lam=window_l(lb); beta=np.exp(lb); th=0.999*beta**-0.5; hit=None
        for (l,tl,thi,p) in W:
            if tl>=th: continue
            if l>ell_S1g(rt,lb,l,th,ed)[0]: continue
            if l*th>np.sqrt(ed*0.5/256): continue
            if t2_ok(l,lam,th,theta,p)[0]: hit=(l,tl,thi); break
        if hit:
            l,tl,thi=hit; td=tdef2(l,lam,theta,thi); ts=tS1g(rt,lb,l,ed,thi)
            return lb,l,max(tl,td,ts)*np.sqrt(beta),tl*np.sqrt(beta),td*np.sqrt(beta),ts*np.sqrt(beta)
    return None
# ---------------- floor_Ab.md (new): conditional S-b term, floor-free, replaces lh (delta_2 of WH (M), c = 1) and adds the A_b tail
# psi_1 scale of h(y):  D (direct loops L_xy, (GI^h_3)):  b = 4 tau2 * 24 G3 (l-1) / lam
#                       R (WH rectangles, (GI_2^rect)):   b = 1728 tau2 G3 [(l-1) + (j-1)^2 l] / lam
# requirement: 2 ybar <= ed/8 (k-coefficient), 48 b (L+1) e^{-L} <= (ed/8) t^4 (mean tail), ybar = b L
def b_h(hr,l,lam,tau2=6.0):
    j=int(round(np.log(l)/np.log(3)))
    if hr=='D': return 4*tau2*24*G3*(l-1)/lam
    return 1728*tau2*G3*((l-1)+(j-1)**2*l)/lam
def hcheck(hr,l,lam,t,ed,tau2=6.0):
    b=b_h(hr,l,lam,tau2); ltg=np.log(ed/8)+4*np.log(t)
    L=Lfix(lambda L: np.log(48*b*(L+1))-ltg); y=b*L
    return (2*y<=ed/8), y, L, b
def ell_S1h(rt,hr,lb,l,t,ed):
    _,dd=ell_S1g(rt,lb,l,t,ed); lam=np.exp(lb)+KW
    if not hcheck(hr,l,lam,t,ed)[0]: return 0.0
    return min(dd['lP'],dd['lm'])
def tS1h(rt,hr,lb,l,ed,thi):
    if l>ell_S1h(rt,hr,lb,l,thi,ed): return None
    lo,hi=np.log(thi)-80,np.log(thi)
    for _ in range(45):
        m=(lo+hi)/2
        if l<=ell_S1h(rt,hr,lb,l,np.exp(m),ed): hi=m
        else: lo=m
    return np.exp(hi)
def first_h(rt,hr,ed,theta,lo_,hi_,st):
    for lb in np.arange(lo_,hi_+1e-9,st):
        W,lam=window_l(lb); beta=np.exp(lb); th=0.999*beta**-0.5; hit=None
        for (l,tl,thi,p) in W:
            if tl>=th: continue
            if l>ell_S1h(rt,hr,lb,l,th,ed): continue
            if l*th>np.sqrt(ed*0.5/256): continue
            if t2_ok(l,lam,th,theta,p)[0]: hit=(l,tl,thi); break
        if hit:
            l,tl,thi=hit; td=tdef2(l,lam,theta,thi); ts=tS1h(rt,hr,lb,l,ed,thi)
            return lb,l,max(tl,td,ts)*np.sqrt(beta),tl*np.sqrt(beta),td*np.sqrt(beta),ts*np.sqrt(beta)
    return None
mode=sys.argv[1]
if mode=="hcheck":
    # table: conditional S-b term at t = 0.999 beta^-1/2 and t = 1e-3 beta^-1/2, ed = 0.5 and 0.05
    for lb in [69.5,72.75,76.0,79.0,83.0,86.25,89.5,90.25]:
        lam=np.exp(lb)+KW; beta=np.exp(lb); lh_old05=np.sqrt(0.5/24320)*np.sqrt(beta/np.log(beta))
        for j in [23,26,28,30]:
            l=3.0**j
            for hr in ['D','R']:
                for ed in [0.5,0.05]:
                    for tf in [0.999,1e-3]:
                        ok,y,L,b=hcheck(hr,l,lam,tf*beta**-0.5,ed)
                        print('logb=%6.2f j=%d hr=%s ed=%.2f t=%.0e*b^-1/2: b=%.3e L=%.2f 2ybar=%.3e (budget %.3e) ratio=%.2e ok=%s'%(lb,j,hr,ed,tf,b,L,2*y,ed/8,2*y/(ed/8),ok))
        # largest 3^j with the conditional S-b constraints at t = beta^-1/2 (ed=0.5), vs old lh (c=1)
        for hr in ['D','R']:
            jm=0
            for j in range(1,200):
                if hcheck(hr,3.0**j,lam,0.999*beta**-0.5,0.5)[0]: jm=j
                else: break
            print('logb=%6.2f hr=%s ed=0.50: largest ell=3^%d (%.3e) with S-b constraints; old lh (c=1) = %.3e; 2H+1 = %.3e'%(lb,hr,jm,3.0**jm,lh_old05,2*2**np.floor(np.log2(np.sqrt(beta)/np.log(beta)))+1))
elif mode=="win":
    for a in sys.argv[2:]:
        nm,pv=a.split('='); P_,v_=pv.split(':'); ROUTES[nm]=(float(P_),float(v_))
    for nm in ROUTES:
        for (ed,theta) in [(0.5,30.),(0.05,10.)]:
            r0=first_g(nm,ed,theta,60,140,0.25)
            print('%s ed=%.2f theta=%g OLD (lh, A_b omitted): %s'%(nm,ed,theta,'first log beta=%.2f ell=3^%d window [%.3g,1)'%(r0[0],round(np.log(r0[1])/np.log(3)),r0[2]) if r0 else 'none'))
            for hr in ['D','R']:
                r=first_h(nm,hr,ed,theta,60,140,0.25)
                if r: print('%s ed=%.2f theta=%g h-route %s: first log beta=%.2f, ell=3^%d, window [%.3g, 1) x beta^-1/2 (t_lam %.3g, t_def %.3g, t_S1 %.3g)'%(nm,ed,theta,hr,r[0],round(np.log(r[1])/np.log(3)),r[2],r[3],r[4],r[5]))
                else: print('%s ed=%.2f theta=%g h-route %s: no window in [60,140]'%(nm,ed,theta,hr))
elif mode=="unc":
    # unconditional (M) floors: ell bound for t_b < beta^-1/2 with C = 1, K_m = 420, ed = 0.5:
    # event/(M) sigma = beta^{-1-1/440}: ell < (ed/(2304 C K_m))^{1/4} beta^{1/1760}
    # mean/Jensen s = beta^{-1-1/220}:     ell < (ed/(2304 C K_m))^{1/4} beta^{1/880}
    # [H] H/V = c_H/beta^2:                ell < (ed beta/(4608 C K_m c_H))^{1/4}
    # second_order budget 2A_b <= (ed/8) V t^4  =>  constants 4608 (floor) and 9216 ([H] entropy form)
    ed=0.5; C=1.0; Km=420.0
    for lb in [69.5,79.0,90.25,140.0,400.0]:
        beta=np.exp(lb); A=(ed/(4608*C*Km))**0.25
        print('logb=%7.2f: ell_sigma=%.3e ell_s=%.3e ell_H=%.3e  beta^(1/3)=%.3e'%(lb,A*beta**(1/1760),A*beta**(1/880),(ed*beta/(9216*C*Km))**0.25,beta**(1/3)))
    A3=(ed/(4608*C*53.0))**0.25
    print('ell=3 (K_m=53): needs log beta > %.0f (sigma), > %.0f (s)'%(1760*np.log(3/A3),880*np.log(3/A3)))
    for lb in [69.5,79.0,90.25]:
        W,lam=window_l(lb); beta=np.exp(lb); th=0.999*beta**-0.5
        lT=[l for (l,tl,thi,p) in W if t2_ok(l,lam,th,30.0,p)[0]]
        print('logb=%6.2f: smallest ell=3^j in Z-window with (T2) at theta=30, t=0.999 beta^-1/2: %s'%(lb,('3^%d = %.3e, ell/beta^(1/3) = %.2f'%(round(np.log(lT[0])/np.log(3)),lT[0],lT[0]/beta**(1/3))) if lT else 'none'))
