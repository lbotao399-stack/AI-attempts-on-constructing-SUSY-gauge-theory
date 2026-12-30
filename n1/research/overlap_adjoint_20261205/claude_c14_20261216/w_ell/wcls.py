# [D] admissibility margins of the proved E3, E4 coefficients (w_ell.md 3.3) at the window points of cls.py (residual_R1p/cls.py@443ed44 arithmetic, verbatim fixed point)
import numpy as np
cE4={'k (t^2 k, coefficient x l)':1.68e6,'m^2':8.37e7,'a_r^2':8.82e6}
for lb,j in ((69.5,23),(79.0,26),(90.25,30)):
    beta=np.exp(lb); lam=beta+236193.3; l=3.0**j; t=0.999*beta**-0.5; tau=l*t
    out=[]
    for nm,b in (('chord',6*0.5/lam),('box',9.48/lam)):
        L=40.0
        for _ in range(60): L=max(1.0,np.log(24*b*(L+1)*16/(tau**2*t**4)))
        out.append((nm,tau**2/(16*b*L),1/(16*b*L)))
    CH0c,CH1c=out[0][1],out[0][2]; CH0b=out[1][1]
    print('logb=%.2f l=3^%d=%.3e tau=%.3e | C^H0_max chord %.3e box %.3e | C^H1_max chord %.3e'%(lb,j,l,tau,CH0c,CH0b,CH1c))
    print('   E4: m^2 coeff %.3e -> margin %.3e ; a_r^2 coeff %.3e -> margin %.3e ; k-term: coeff/tau^2 = %.3e vs 1/16 -> margin %.3e'%(
        cE4['m^2']*l,CH0c/(cE4['m^2']*l),cE4['a_r^2']*l,CH0b/(cE4['a_r^2']*l),cE4['k (t^2 k, coefficient x l)']/l,(1/16)/(cE4['k (t^2 k, coefficient x l)']/l)))
    print('   E3: (H1) coeff on m^2: %.3e -> margin %.3e'%(1152*322.8,CH1c/(1152*322.8)))
    print('   numerics-level (W_l) weight c*l*Swf, c=0.2: margin %.3e ; c*l^2 (inadmissible check): %.3e'%(CH0c/(0.2*l),CH0c/(0.2*l*l)))
