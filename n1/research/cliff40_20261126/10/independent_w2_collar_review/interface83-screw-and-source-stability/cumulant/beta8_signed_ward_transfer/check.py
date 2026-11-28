from fractions import Fraction as F
from math import factorial,isqrt
import json
V=1296; E=4*V; n=12*V; p=n//2
eta=F(1,41472); rho=F(1,10**7); k=eta+rho
green=F(141200561,467026560)
S=10**24
def sqrt_up(x):
    y=F(isqrt(x.numerator*S*S//x.denominator)+1,S)
    assert y*y>x
    return y
def sqrt_down(x):
    y=F(isqrt(x.numerator*S*S//x.denominator),S)
    assert y*y<=x
    return y
def haar_at(x):
    b=sqrt_down((1-2*x)/V)
    a=b-sqrt_up(x*green)
    assert a>0 and b>a and (b-a)**2>=x*green and b*b<=(1-2*x)/V
    s=sqrt_up(2*x)/a
    d=s/F(432)
    assert 0<d<2
    N=int(16/d**2)
    q=(s+144*d)**2
    # Simplify Farey denominators to keep the power check small.
    million=10**9
    q=F(q.numerator*million//q.denominator+1,million)
    L=N**V*q.numerator**E
    R=(4*q.denominator)**E*factorial(E)
    def bound(t):return L*10**t<R
    b_lo,b_hi=14000,15500
    assert bound(b_lo) and not bound(b_hi)
    while b_hi-b_lo>1:
        mid=(b_lo+b_hi)//2
        if bound(mid):b_lo=mid
        else:b_hi=mid
    return b_lo
ne=haar_at(eta); en=haar_at(k)
assert ne>=14767 and en>=14600
# Exact global original #53 unitary-spin coefficient bound (all 6 sink/source loops).
C=1412
assert C*C>144**2*16*6
avg=F(p,p-1)*((4+eta)**2+4)
# Squared raw minor cap; compare exactly, no logarithm/sqrt.
Rexp=5062
assert C**2*avg**(p-1)<10**(2*Rexp)
assert ((4+eta)**2+4)**(p//2)<10**5059
Pplus=F(1,10**9224); qrel=F(1,10**(ne-5059-9224))
Bbad=F(1,10**(en-Rexp))/Pplus
Bneg=F(1,10**(ne-Rexp))/Pplus
abs_mark=1412/rho+Bbad
delta=2*(qrel*abs_mark+Bneg)/(1-qrel)
assert abs_mark<F(1413,1)*10**7 and delta<F(2825,10**487)
det=4*abs_mark*delta+2*delta**2
assert det<F(2,10**473)
mant=lambda x,e: float(x*(10**e))
print(json.dumps(dict(status='PASS',scope='original N6 beta8 all 18 native linear mark channels; not sign/calibration of Ward determinant',
 mass_abs_cap=str(eta),rho=str(rho),enlarged_bad_threshold=str(k),
 verified_Haar_negative_support_upper=f'10^-{ne}',verified_Haar_enlarged_bad_upper=f'10^-{en}',
 max_original_O_good='1412/rho',global_raw_signed_mark_cap=f'10^{Rexp}',
 promoted_negative_mark_over_Pplus=f'10^-{ne-Rexp-9224}',bad_mark_over_Pplus_upper=f'10^-{en-Rexp-9224}',
 absolute_ensemble_mean_upper='1.413e10',negative_vacuum_over_Pplus_upper=f'10^-{ne-5059-9224}',
 signed_minus_absolute_upper='2.825e-484',native_D_and_B_difference_upper='2e-473',
 signed_minus_absolute_bound_in_e_minus_484=mant(delta,484),det_difference_bound_in_e_minus_473=mant(det,473)),indent=2))

