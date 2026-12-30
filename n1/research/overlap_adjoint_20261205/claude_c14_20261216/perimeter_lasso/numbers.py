import numpy as np
d=4; a0=np.log(1+1/(4*d)); S=2/np.tanh(a0/2)**d; G3=0.2527310099
f1=1.4293; f1as=6*G3; f2=0.4212; f2h=0.3709; vmax=2.41; f1rig=24*G3
print('alpha0=%.5f S=%.5e S^2=%.4e'%(a0,S,S*S))
print('rigorous f1,f2,vmax <= 24 G3 = %.4f ; 40 G3 = %.3f (V1(C)<=4G3|C|, |C|<=10l-8)'%(f1rig,40*G3))
c1=65536*S*S; c2=16384*S*S; c3=6144*S*S
print('route1: l_1 = %.3e * f1 * (1+th) sG^2 a/(eps(1-del)eta^2) ; f1=1.4293 -> %.3e'%(c1,c1*f1))
print('route2: l_2 = %.3e * f2 * (1+th) sG^2 a/(m0^2 eps(1-del)eta^2) ; f2=0.4212 -> %.3e ; hier f2=0.3709 -> %.3e'%(c2,c2*f2,c2*f2h))
print('route3: l_3 = %.3e * f2 * kappa (1+th) sG^2 (1+K0p)/(m0^2 eps(1-del)eta^2) -> %.3e'%(c3,c3*f2))
print('t_lambda^(1) prefactor 256*S = %.3e ; old 1486*S = %.3e'%(256*S,1486*S))
# A-floor of Theorem Z1 as stated (lemma_Z_mean:87): A_1/V <= 1.58e8 j S^2 C sigma/beta ; need <= (eps/4)(1-del)eta^2 l^2 t^6
print('t_A (Z1 as stated) = [%.3e j C/(eps(1-del)eta^2 l^2)]^(1/6) beta^(-1/3-1/2640); prefactor^(1/6) at jC/(..)=1: %.3e'%(4*1.58e8*S*S,(4*1.58e8*S*S)**(1/6)))
# perimeter event version: A_1/V >= 5.03e7 (1+th) sG^2 vmax S^2 l sigma'/beta
c=98304*512*vmax*S*S
print('perimeter event floor coefficient 98304*512*vmax*S^2 = %.3e ; t_A^P = [%.3e*8C_K2 (1+th)sG^2/(eps(1-del)eta^2 l)]^(1/6) beta^(-441/1320)'%(c,4*c))
# beta_min for route 1/2 with a = 2 log beta + log(7.9e5 vmax S^2 C_T/(eps eta^2 l^5)), eps=eta=sG=1, th,del->0, C_T=2^{3/2}/e (K0=0)
CT=2**1.5/np.e
def amin(beta,l):
    return 2*np.log(beta)+np.log(8*98304*vmax*S*S*CT/l**5)
for name,coef in [('route1',c1*f1),('route2',c2*f2h)]:
    for lb in np.arange(10,400,0.5):
        beta=np.exp(lb); H=2**np.floor(np.log2(np.sqrt(beta)/np.log(beta))); lmax=2*H+1
        js=np.arange(1,int(np.log(lmax)/np.log(3))+1); ls=3.0**js
        ok=[l for l in ls if l>coef*amin(beta,l) and l<=lmax]
        if ok:
            print('%s: smallest log(beta)=%.1f (beta=%.2e): 2H+1=%.3e, admissible ell=3^j from %.3e, a=%.1f'%(name,lb,beta,lmax,min(ok),amin(beta,min(ok)))); break
# B_T: log N = (pi^2/3)(beta - beta_*) approx
print('B_T: log N ~ (pi^2/3) beta')
# Gaussian (exact leading order) constants
for nm,F in [('3 F1/ell (block avg of E||1-g||^2 * lambda/ell), hier l=81',3*1.4293),('12 F2/ell (E eps_b^2 * lambda/ell), canon asympt',12*f2),('12 F2/ell hier l=27',12*f2h),('area-type E<eps^2>: 32 C G_M/beta <= 8.6e3 C l^2/beta','')]:
    print(nm,F)
print('lambda=beta+2kappa_w: 2kappa_w=236193.3; lambda_min=57597')
print('collar: 1/lambda at beta=30: %.3e'%(1/(30+236193.3)))
