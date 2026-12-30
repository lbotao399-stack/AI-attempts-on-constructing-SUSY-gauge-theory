import numpy as np
d=4; mu=2**-0.5; G3=0.2527310099; vmax=2.41; f1=1.4293; f2h=0.3709; f2c=0.4212
a0=np.log(1+1/(4*d)); S_old=2/np.tanh(a0/2)**d
Sp=1/(2*np.sqrt(2)*mu)   # S'^2 = 1/(8 mu mu'), mu=mu'=2^-1/2
print('S_old=%.5e S_old^2=%.4e | S\'=%.4f S\'^2=%.4f | ratio S^2/S\'^2=%.4e'%(S_old,S_old**2,Sp,Sp**2,S_old**2/Sp**2))
# decay rates and locality sums
aCT=np.log(1+1/(2*np.sqrt(2)*d)); r=mu/7.0; rho=(1+r)/(1-r); th=0.5*np.log(rho); aMax=np.log(1+mu/d)
for nm,a in [('alpha_0 (Prop L)',a0),('CT, per-direction unitary bound, margin 1/2',aCT),('HJL Chebyshev/Bernstein theta',th),('CT supremum log(1+mu/d)',aMax)]:
    print('%-45s alpha=%.5f  2coth(alpha/2)^4=%.4e  (squared %.3e)'%(nm,a,2/np.tanh(a/2)**4,(2/np.tanh(a/2)**4)**2))
print('HJL: sqrt(u/v)=mu/||H||=%.6f rho=(1+r)/(1-r)=%.6f theta=(1/2)log rho=%.6f'%(r,rho,th))
CT=2**1.5/np.e
def search(S2,coef_l,label,full=False,theta=1.0,cmax=None):
    for lb in np.arange(5,400,0.1):
        beta=np.exp(lb); H=2**np.floor(np.log2(np.sqrt(beta)/np.log(beta))); lmax=2*H+1
        if lmax<3: continue
        js=np.arange(1,int(np.log(lmax)/np.log(3)+1e-9)+1); ok=[]
        for l in 3.0**js:
            if cmax is not None and l>cmax*(beta/np.log(beta))**0.25: continue
            KA=98304*vmax*S2*CT*(1+(theta if full else 0))
            a=max(0.0,2*lb+np.log(8*KA/l**5))
            fac=(2 if full else 1)*(1+(theta if full else 0))
            if not l>fac*coef_l*S2*a: continue
            if full:
                p=max(1.0,3+np.log(4.72e7*S2/l**5)/lb); K=24*p*G3; n=10*l; Ln=np.ceil(np.log2(n))+1
                if 40*K*lb*l*Ln**2>beta: continue
                if beta<2*3.2768e6*S2*(1+1/theta)*K**2*lb**2*Ln**2: continue
            ok.append((l,a))
        if ok:
            l,a=min(ok); print('%s: smallest log(beta)=%.1f (beta=%.2e) 2H+1=%.3e ell=3^%d=%.3e a=%.2f'%(label,lb,beta,lmax,round(np.log(l)/np.log(3)),l,a)); return
    print(label,': none up to log beta=400')
search(S_old**2,65536*f1,'old route1 (check: 96.5)'); search(S_old**2,16384*f2h,'old route2 (check: 92.5)')
print('new: l_1 = %.4e (1+th) sG^2 a/(eps(1-del)eta^2); l_2 = %.4e (hier f2) / %.4e (canon f2); l_3 = %.4e kappa(...)'%(65536*Sp**2*f1,16384*Sp**2*f2h,16384*Sp**2*f2c,6144*Sp**2*0.42))
print('new: t_lambda^(1) prefactor 256S\'=%.1f, t_lambda^(2) 128S\'=%.1f; Z1-as-stated t_A prefactor (4*1.58e8*S\'^2)^(1/6)=%.2f; old 1486S -> 1486S\'=%.0f'%(256*Sp,128*Sp,(4*1.58e8*Sp**2)**(1/6),1486*Sp))
search(Sp**2,65536*f1,'new route1, repo convention (eps=eta=sG=1, th,del->0, K0=0, remainders ignored)')
search(Sp**2,16384*f2h,'new route2, repo convention')
search(Sp**2,65536*f1,'new route1, all constraints (theta=1, half shares, range 4kK n Ln^2<=1, delta-remainder)',full=True)
search(Sp**2,65536*f1,'new route1, repo convention + ell<=(beta/log beta)^(1/4) (c_max=1)',cmax=1.0)
search(S_old**2,65536*f1,'old route1, repo convention + ell<=(beta/log beta)^(1/4) (c_max=1)',cmax=1.0)
lam=236193.3
print('collar proxy: l_1 beta/lambda = %.4f a beta (old %.3e a beta)'%(65536*Sp**2*f1/lam,65536*S_old**2*f1/lam))
