# [D] chain arithmetic for local weights in (Z_mean) (lemma_Z_mean 1): budget (eps/16)(1-delta)eta^2 tau^2 per unit k for the k-coefficient
import numpy as np
for lb,j in ((69.5,23),(79.0,26),(90.25,30)):
    beta=np.exp(lb); lam=beta+236193.3; l=3.0**j; t=0.999*beta**-0.5; tau=l*t
    for nm,b in (('fine chord^2 (V_1(dp)=0.5, tau_G^2=6)',6*0.5/lam),('box-gauge a^2 (v=9.48/lam, box_gauge)',9.48/lam)):
        # psi_1 scale b, tail L: 24 b (L+1) e^{-L} <= (1/16) tau^2 t^4 (per site, rho<=12, V-extensive) -> fixed point
        L=40.0
        for _ in range(60): L=max(1.0,np.log(24*b*(L+1)*16/(tau**2*t**4)))
        print('logb=%.2f l=3^%d tau=%.3e %s: b=%.3e L=%.1f  C_max(tau^2 c rho)=%.3e  C_max(c rho)=%.3e  l^2=%.2e l^4=%.2e'%(lb,j,tau,nm,b,L,1/(16*b*L),tau**2/(16*b*L),l**2,l**4))
