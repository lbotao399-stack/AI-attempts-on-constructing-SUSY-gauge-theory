# arithmetic for sigma4_qgain.md (d=4, eta1=eta2=1/4, theta=1, mu=2^-1/2, r>=1/t)
import math
d=4; e1=e2=0.25; om=1-e1-e2; C1=3.5/e1+1800*(3-2*math.sqrt(2)); th=1.0; mu=2**-0.5
wmax=4*d*(d-1)                      # w(x)=sum_{p ni x} omega_p <= 2*2d(d-1)
AH=28*(1+th)+math.pi**2*e2+math.pi**2*wmax/8
print("C1=%.2f omega=%.2f  A_H=28(1+th)+pi^2 eta2+pi^2 wmax/8=%.2f"%(C1,om,AH))
cc=28*(1+1/th)*d/(4*math.pi*mu)
print("commutator coeff 28(1+1/th) d/(4 pi mu)=%.3f ; /omega=%.3f"%(cc,cc/om))
print("weight coeffs /omega: 4d C1=%.4g, 4d(2+8/eta2)=%.4g"%(4*d*C1/om,4*d*(2+8/e2)/om))
# D^2 from w_ell@P:76: D2 <= 12.93 t^2 k + 645.7 m2 + 68 a2 + 2.47 t^2 w
a=AH/om
print("Hess t^2D2 coeff=%.2f -> t^4k: %.4g ; t^2 m2: %.4g ; t^2 a2: %.4g ; t^4 w: %.4g"%(a,a*12.93,a*645.7,a*68,a*2.47))
c4=6*d*(d-1)*a*12.93
print("sigma^2 <= 6d(d-1) Hess + 16 d^2 (d-1) sum wf# rho : 6d(d-1)=%d, c_4=%.4g, 16d^2(d-1)=%d"%(6*d*(d-1),c4,16*d*d*(d-1)))
# E5 unblocked: ||E5||^2 <= d C_l^2 Hess,  d C_l^2 t^4 = d (1-1/l)^2 tau^4/4
print("E5 k-term coefficient C'_0 = d/4 * a*12.93 * (1-1/l)^2 = %.4g (1-1/l)^2"%(d/4*a*12.93))
for lb,m16 in ((69.50,6.7e5),(79.00,1.2e7),(90.25,1.4e8)):
    print(" logbeta %.2f: k-margin (tau^2/16)/(C'_0 tau^4) = %.3g"%(lb,m16*16/(d/4*a*12.93)))
