from fractions import Fraction as F
from math import isqrt, factorial
import json
eta=F(1,41472); rho=F(7,10**6)
V=1296; E=4*V; p=6*V
x=eta+rho; S=10**24
def sqr(x,up):
    return F(isqrt(x.numerator*S*S//x.denominator)+int(up),S)
b=sqr((1-2*x)/V,False); g=F(141200561,467026560)
a=b-sqr(x*g,True)
assert a>0 and (b-a)**2>x*g
s=sqr(2*x,True)/a; d=s/432; N=int(16/d**2)
assert 0<d<2
q=(s+144*d)**2
q=F(int(q*10**9)+1,10**9)
lhs=N**V*q.numerator**E
rhs=(4*q.denominator)**E*factorial(E)
assert lhs*10**14297<rhs
sigma=F(p,p-1)*((4+eta)**2+4)
caps={}
for name,c2,C,e in [('B',497664,706,5061),('J2_or_J3',7962624,2822,5062),('A',5971968,2444,5062)]:
    assert C*C>c2 and c2*sigma**(p-1)<10**(2*e)
    caps[name]=dict(H=str(C/rho),clipping_bias=f'1e-{14297-e-9224}')
def ratio(aa,bb,dA,dB):
    ell=bb[0]-dB; hi=bb[1]+dB
    if ell>hi or ell<=0<=hi: return None
    num=(aa[0]-dA,aa[1]+dA)
    vals=[v/b for v in num for b in (ell,hi)]
    return min(vals),max(vals)
# Signed estimates are NOT these invented values. This pure interval fixture
# verifies denominator refusal and the negative-denominator corner order.
z=F(0); ep=F(1,10**9)
assert ratio((F(1),F(2)),(-ep,ep),z,ep) is None
assert ratio((F(1),F(2)),(F(-3),F(-2)),z,z)==(F(-1),F(-1,3))
print(json.dumps(dict(scope='fixed bare native ABS target; no samples',haar='1e-14297',m=['-1/65536','0','1/65536'],caps=caps,interval_fixtures='2 PASS'),indent=2))
