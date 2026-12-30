# Part 0: conditional window (G_0/GI, G_c assumed) along B_T, S'=1/2, collar stiffness lambda=beta+2kappa_w in the lasso tails.
# Formulas: perimeter_lasso.md@0eada15 Sec.3.3 (PL), sharp_locality.md@0eada15 Sec.3 (numbers_S.py search), with beta -> lambda in
# every tail/stiffness slot (t_lambda, a, p, kappa_K) and beta kept in the target t=beta^{-1/2}, in H (RM) and in ell_max.
import numpy as np
G3=0.2527310099; vmax=2.41; f1=1.4293; S2=0.25; CT=2**1.5/np.e
def ok_at(lb,k2,full,cmax,theta=1.0):
    beta=np.exp(lb); lam=beta+k2
    H=2**np.floor(np.log2(np.sqrt(beta)/np.log(beta))) if np.sqrt(beta)/np.log(beta)>=1 else 0
    lmax=2*H+1
    if lmax<3: return None
    js=np.arange(1,int(np.log(lmax)/np.log(3)+1e-9)+1); res=[]
    for l in 3.0**js:
        if cmax is not None and l>cmax*(beta/np.log(beta))**0.25: continue
        th=theta if full else 0.0
        thi=min(beta**-0.5,1/(16*l))          # W1:63 upper end min(beta^{-1/2}, sqrt(eps delta)/(16 ell)), eps=delta=1
        KA=98304*vmax*S2*CT*(1+th)
        a=max(0.0,np.log(8*KA)-np.log(lam)-5*np.log(l)-6*np.log(thi))   # A_1 <= (1/8) ell^2 t^6 V at t=thi (PL:147 with beta->lam, beta^{-1/2}->thi)
        fac=(2 if full else 1)*(1+th)
        tl2=fac*65536*f1*S2*a/(l*lam)          # t_lambda^2 (PL:134, S->S', beta->lam)
        if not tl2<thi**2: continue
        if full:
            p=max(1.0,(np.log(4.72e7*S2)-5*np.log(l)-6*np.log(thi))/np.log(lam)); K=24*p*G3; n=10*l; Ln=np.ceil(np.log2(n))+1
            if 40*K*np.log(lam)*l*Ln**2>lam: continue                                  # range 4 kappa_K n Ln^2 <= 1
            if lam**2*thi**2<2*3.2768e6*S2*(1+1/theta)*K**2*np.log(lam)**2*Ln**2: continue   # delta-remainder, half budget
        res.append((l,a))
    return min(res) if res else None
def scan(k2,full,cmax,label):
    first=None; gaps=0; last=None
    for lb in np.arange(0.5,420,0.05):
        r=ok_at(lb,k2,full,cmax)
        if r and first is None: first=(lb,r)
        if first and not r: gaps+=1; last=lb
    if first is None: print('%-70s none up to log beta=420'%label); return
    lb,(l,a)=first; beta=np.exp(lb)
    print('%-70s log beta_0=%6.2f beta_0=%.3e ell=3^%d a=%.2f  log N_0~(pi^2/3)beta_0=%.3e  failures above beta_0: %d, last failure log beta=%s'%(label,lb,beta,round(np.log(l)/np.log(3)),a,np.pi**2/3*beta,gaps,('%.2f'%last) if last else '-'))
for k2,kn in [(0.0,'no collar (lambda=beta)'),(57597.0,'2kw=57597 (RL lower bound)'),(236193.3,'2kw=236193.3 (RL)')]:
    scan(k2,False,None,'repo convention, '+kn)
    scan(k2,True,None,'all constraints (theta=1, halves, range, delta-rem), '+kn)
    scan(k2,False,1.0,'repo convention + ell<=(beta/log beta)^(1/4), '+kn)
    scan(k2,True,1.0,'all constraints + ell<=(beta/log beta)^(1/4), '+kn)
# small-beta regime on B_T: what fails at beta = 1..1e4 with 2kw = 236193.3
print('--- small beta, 2kw=236193.3, repo convention: required ell > 0.0991 a beta vs 2H+1')
for beta in [1,3,10,30,100,300,1e3,3e3,1e4,3e4,1e5]:
    lb=np.log(beta); lam=beta+236193.3
    H=2**np.floor(np.log2(np.sqrt(beta)/np.log(beta))) if beta>1 and np.sqrt(beta)/np.log(beta)>=1 else 0
    l=3.0; KA=98304*vmax*S2*CT; a=max(0.0,3*lb-np.log(lam)+np.log(8*KA/l**5))
    print('beta=%8.0f 2H+1=%5d  a(ell=3)=%.2f  ell_1 a beta/lam=%.3f  range: 40K log(lam) ell Ln^2 / lam (p=1, ell=3) = %.3f'%(beta,2*H+1,a,65536*f1*S2*a*beta/lam,40*24*G3*np.log(lam)*3*36/lam))
# LMC Sec.6 S_1-gradient window (chain W1 2.2): t_lo<beta^{-1/2} <=> ell < K^{-1/4} beta^{1/1760}, K=3072(24-16 sqrt2) C_W C, C=1
CW=3600*4*9**4*6; K=3072*(24-16*np.sqrt(2))*CW
print('LMC t_lo: K=%.3e K^(1/4)=%.1f; need ell>=3 => log beta >= 1760*log(3 K^(1/4)) = %.0f'%(K,K**0.25,1760*np.log(3*K**0.25)))
lbx=1760*(np.log(K**0.25)+np.log(65536*f1*S2*1.0)); print('with ell > 2.34e4 a (beta>>2kw), a~2 log beta: log beta >~ %.0f (iterate)'%lbx)
lb=lbx
for _ in range(20): a=2*lb+np.log(8*98304*vmax*S2*CT); lb=1760*(np.log(K**0.25)+np.log(65536*f1*S2*a))
print('fixed point log beta = %.0f, a=%.1f'%(lb,a))
# which constraint binds (full mode, 2kw=236193.3, no ell_max): per log beta, for each ell=3^j <= 2H+1, flags (tl,range,rem)
print('--- binding constraints, full mode, 2kw=236193.3: log beta: [ell=3^j: t_lambda ok, range ok, delta-rem ok]')
for lb in [5,10,15,20,25,30,33,34.8,35,38]:
    beta=np.exp(lb); lam=beta+236193.3; H=2**np.floor(np.log2(np.sqrt(beta)/np.log(beta))); out=[]
    for j in range(1,int(np.log(2*H+1)/np.log(3)+1e-9)+1):
        l=3.0**j; thi=min(beta**-0.5,1/(16*l)); KA=98304*vmax*S2*CT*2
        a=max(0.0,np.log(8*KA)-np.log(lam)-5*np.log(l)-6*np.log(thi)); tl=4*65536*f1*S2*a/(l*lam)<thi**2
        p=max(1.0,(np.log(4.72e7*S2)-5*np.log(l)-6*np.log(thi))/np.log(lam)); K=24*p*G3; Ln=np.ceil(np.log2(10*l))+1
        rg=40*K*np.log(lam)*l*Ln**2<=lam; rm=lam**2*thi**2>=2*3.2768e6*S2*2*K**2*np.log(lam)**2*Ln**2
        out.append('%d:%d%d%d'%(j,tl,rg,rm))
    print('log beta=%5.1f 2H+1=%.2e  %s'%(lb,2*H+1,' '.join(out)))
