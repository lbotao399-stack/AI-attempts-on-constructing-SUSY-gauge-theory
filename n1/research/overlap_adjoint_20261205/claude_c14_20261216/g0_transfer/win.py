import numpy as np
d=4; a0=np.log(1+1/(4*d)); S=2/np.tanh(a0/2)**d; G3=0.2527310099
f1=1.4293; f2h=0.3709; vmax=2.41
c1=65536*S*S*f1; c2=16384*S*S*f2h
CT=2**1.5/np.e
RF=2*np.arcsin(1/120); j0=np.cos(RF)**4; lj=-np.log(j0)
print('R_F=%.6e j0=%.7f log(1/j0)=%.5e log(2.54)=%.5f'%(RF,j0,lj,np.log(2.54)))
def a1M(M): return (2.54+2)/(2.54-2) + (np.log(48*M)+lj*M)/np.log(2.54)
for M in [1,10,100,1e3,1e4,1e6,1e12,1e18,1e19]:
    a=a1M(M); print('M=%.0e a1^(M) > %.4e  (a_2=3) p-1 < %.4e q > %.4e ; (any a_2>1) p-1 < %.4e q > %.4e'%(M,a,1/(3*a),1+3*a,1/a,1+a))
def amin(beta,l,q,K0): return 2*np.log(beta)+np.log(8*98304*vmax*S*S*CT*q*np.exp(K0)/l**5)
def bmin(coef,q,K0):
    for lb in np.arange(10,2000,0.25):
        beta=np.exp(lb); H=2**np.floor(np.log2(np.sqrt(beta)/np.log(beta))); lmax=2*H+1
        js=np.arange(1,int(np.log(lmax)/np.log(3))+1); ls=3.0**js
        ok=[l for l in ls if l>coef*q*amin(beta,l,q,K0) and l<=lmax]
        if ok: return lb,beta,lmax,min(ok),amin(beta,min(ok),q,K0)
    return None
for q in [1,1+a1M(1),1+3*a1M(1),24.36,100,1e3,1e4]:
  for K0 in [0,10]:
    for nm,cf in [('route1',c1),('route2',c2)]:
        r=bmin(cf,q,K0)
        print('q=%.4g K0=%g %s: log beta=%.2f beta=%.3e 2H+1=%.3e ell>=%.3e a=%.1f'%((q,K0,nm)+r))
# area-type reversion: q_y >= 3 a1^(|C_y|) >= 1.79e-3|C_y|; proxy >= 1.79e-3 |C|V1/beta >= 1.79e-3 V1^2/(4G3 beta)
print('coef 3*lj/log2.54 = %.4e ; /(4G3) = %.4e'%(3*lj/np.log(2.54),3*lj/np.log(2.54)/(4*G3)))
for f in [0.6913,1.4293]:
    print('f1=%.4f: l1_eff/l = 65536 S^2 * %.4e f1^2 a = %.4e a'%(f,3*lj/np.log(2.54)/(4*G3),65536*S*S*3*lj/np.log(2.54)/(4*G3)*f*f))
# required per-box floor for event A^c at t=beta^-1/2 (A_1 term 4dS*12S*64*d V/l^4 * phi <= (eps/8) l^2 t^6 V)
print('phi_req = l^6/(%.4e beta^3)'%(8*4*d*12*64*d*S*S))
for lb,l in [(92.5,1.351e18),(96.5,1.216e19)]:
    beta=np.exp(lb); print('log beta=%.1f l=%.3e: phi_req=%.3e ; (beta/log beta)^(1/4)=%.3e ; area floor l^3 beta^(-1-1/440)=%.3e'%(lb,l,l**6/(8*4*d*12*64*d*S*S*beta**3),(beta/lb)**0.25,l**3*beta**(-1-1/440)))
c=lj/np.log(2.54)/(4*G3)
print('area reversion (a_2>1): q_y V1 >= %.4e V1^2 ; l1_eff/l = 65536 S^2 c f1^2 a = %.4e a (f1=.6913), %.4e a (f1=1.4293)'%(c,65536*S*S*c*0.6913**2,65536*S*S*c*1.4293**2))
print('e^{(p-1)M beta/4800} route: l_1 >= 65536 S^2 f1 M beta/4800 = %.3e f1 M beta'%(65536*S*S/4800))
