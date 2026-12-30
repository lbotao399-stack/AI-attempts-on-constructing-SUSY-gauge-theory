# [D] admissibility of the weight coefficients of the unblocked route (w_prime.md 5); fixed point verbatim from wcls.py (= residual_R1p/cls.py@443ed44 arithmetic)
import numpy as np
from math import comb
d=4; bL=0.348   # bL: 2D U(1) numerical sup of (Lam2 - 9.27 t^4 k)/Swf (ana.out); proxy only
for lb,j in ((69.5,23),(79.0,26),(90.25,30)):
    beta=np.exp(lb); lam=beta+236193.3; l=3.0**j; t=0.999*beta**-0.5; tau=l*t
    b=6*0.5/lam; L=40.0
    for _ in range(60): L=max(1.0,np.log(24*b*(L+1)*16/(tau**2*t**4)))
    CH0=tau**2/(16*b*L); CH1=1/(16*b*L)
    C2=l*(l-1)/2; cw=d*C2*C2*bL
    print('logb=%.2f l=3^%d: C^H0_max=%.3e C^H1_max=%.3e | (H0) coeff d C(l,2)^2 bL=%.3e margin %.3e | if weight were t^2*r: (H1) coeff d C(l,2)^2 bL/l^2=%.3e vs C^H1_max margin %.3e | flat k-term C0p=4d(1-1/l)^2=%.3f: margin (tau^2/16)/(C0p tau^4)=%.3e'%(
        lb,j,CH0,CH1,cw,CH0/cw,cw/l**2,CH1/(cw/l**2),4*d*(1-1/l)**2,1/(16*4*d*(1-1/l)**2*tau**2)))
