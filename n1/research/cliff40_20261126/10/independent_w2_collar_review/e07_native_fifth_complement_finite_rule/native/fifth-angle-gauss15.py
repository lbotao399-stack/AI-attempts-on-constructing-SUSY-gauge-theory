from check import I
from fractions import Fraction as F
import mpmath as mp
from math import comb, factorial
import json
m=15;D=29;mp.mp.dps=90
def haar(j):
 if j%2:return F(0)
 k=j//2;return F(comb(2*k,k),(k+1)*4**k)
term=[F(24**j,factorial(j)) for j in range(200)]
tail=F(24**200,factorial(200))/(1-F(24,201))
raw=[sum((v*haar(j+k) for j,v in enumerate(term)),F(0)) for k in range(D+1)]
from collections import namedtuple
Rat=namedtuple('Rat','l h')
def ratio(v):
 a=[x/y for x in (v-tail,v+tail) for y in (raw[0]-tail,raw[0]+tail)]
 return Rat(min(a),max(a))
mom=list(map(ratio,raw))
def cv(x):
 v=F(x);return mp.mpf(v.numerator)/v.denominator
f=[cv((w.l+w.h)/2) for w in mom]
H=mp.matrix([[f[i+j] for j in range(m)]for i in range(m)])
K=mp.matrix([[f[i+j+1] for j in range(m)]for i in range(m)])
A=mp.cholesky(H)**-1
J=A*K*A.T; E,V=mp.eigsy((J+J.T)/2)
b=2**75
X=[F(int(mp.nint(e*b)),b) for e in E]
W=[F(int(mp.nint(V[0,i]**2*b)),b) for i in range(m)]
assert X==sorted(set(X)) and min(X)>-1 and max(X)<1 and min(W)>0
def chev(k):
 a,b=[F(1)],[F(0),F(1)]
 if k==0:return a
 for j in range(1,k):
  c=[F(0)]+[2*x for x in b]
  for i,x in enumerate(a):c[i]-=x
  a,b=b,c
 return b
def sp(p,x):return sum(c*x**i for i,c in enumerate(p))
res=[]
for k in range(D+1):
 p=chev(k)
 lo=sum(x*(M.l if x>0 else M.h) for x,M in zip(p,mom))
 hi=sum(x*(M.h if x>0 else M.l) for x,M in zip(p,mom))
 q=sum(w*sp(p,x) for w,x in zip(W,X))
 res.append(max(abs(q-lo),abs(q-hi)))
# ||truncated raw polynomial||∞ <26 from e^8 * .00858 + tail.
assert F(858,100000)*F(68,25)**8+F(1,10**11)<26
# Chebyshev coefficients <=2||P||∞ under standard probability normalization.
polyErr=52*sum(res)
assert polyErr<F(1,10**17)
eps25=F(714,10**14) # directed rounded majorant from FIFTH-ANGLE-FINITE
total=eps25*(1+sum(W))+polyErr
assert total<F(143,10**13)
# Omitted lowest-weight nodes use |actual G|<26, no inferred samples.
skip2=total+26*sum(W[:2]);skip3=total+26*sum(W[:3])
assert skip2<F(145,10**13) and skip3<F(63,10**12)
# Actual paired caps' subtracted raw mass bounded using same mu24.
assert (raw[0]-tail)*200>sum(term)+tail
cap_upper=F(45)*F(1,20480)**3*(F(1124,10**8)+F(4471,10**15))
assert cap_upper<F(6,10**17)
assert skip2+cap_upper<F(145,10**13) and skip3+cap_upper<F(63,10**12)
print(json.dumps(dict(status='TRUE_FULL_RADIAL_TILT24_15_NODE_EXACT_DYADIC_PORT',sampled_marks='none, register native from future receipts',degree=D,
 theta_node_parameter_x_exact=list(map(str,X)),weights_exact=list(map(str,W)),w_sum_exact=str(sum(W)),
 x_display=list(map(float,X)),weights_display=list(map(float,W)),
 interval_chebyshev_total_error_display=float(sum(res)),native_polynomial_quadrature_error_display=float(polyErr),
 full_G_error_upper_exact=str(F(143,10**13)),
 paired_cap_complement_using_last_13_error_upper_exact=str(F(145,10**13)),
 paired_cap_complement_using_last_12_error_upper_exact=str(F(63,10**12)),
 true_paired_cap_raw_subtraction_upper_display=float(cap_upper))))
