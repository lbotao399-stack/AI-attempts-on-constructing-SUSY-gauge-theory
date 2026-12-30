import numpy as np
from math import lgamma
d=4; a0=np.log(1+1/(4*d)); S=2/np.tanh(a0/2)**d
f1=1.4293; f2h=0.3709; vmax=2.41; CT=2**1.5/np.e
c1=65536*S*S*f1; c2=16384*S*S*f2h
PH=8*4*d*12*64*d*S*S
for q in [24.36,38.68]:
    m=2*np.exp((lgamma(q+1.5)-lgamma(1.5))/q)
    print('q=%.2f: (E chi2_3^q)^(1/q)=%.3f, /3=%.3f ; exp-route factor q=%.2f'%(q,m,m/3,q))
def amin(beta,l,q): return 2*np.log(beta)+np.log(8*98304*vmax*S*S*CT*q/l**5)
# N*-split: q(beta,l) = 1+3*a1*n, n = sqrt2*Ks*Bsz/rho*(PH*beta^3/l^6)^(1/4), a1=12.561 (M=1 lower bound), Ks=12, rho=1
a1=12.561; Ks=12.0
for Bsz in ['1','l']:
  for nm,coef in [('route1',c1),('route2',c2)]:
    found=None
    for lb in np.arange(10,700,0.25):
        beta=np.exp(lb); H=2**np.floor(np.log2(np.sqrt(beta)/np.log(beta))); lmax=2*H+1
        js=np.arange(1,int(np.log(lmax)/np.log(3))+1); ls=3.0**js
        for l in ls:
            B=1.0 if Bsz=='1' else l
            n=np.sqrt(2)*Ks*B*(PH*beta**3/l**6)**0.25; q=1+a1*n
            if l>coef*q*amin(beta,l,q): found=(lb,beta,l,n,q); break
        if found: break
    print('N*-split |B|=%s %s:'%(Bsz,nm), 'log beta=%.2f beta=%.3e ell=%.3e n=%.3e q=%.3e'%found if found else 'none up to log beta=700')
