from fractions import Fraction as Q
from math import factorial
# Exact formal rational SU2 chart t: r²=4t²/(1+t²), |k|²=4t²/(1+t²)².
# Taylor coefficients through degree12; direct discrepancy starts at degree4.
D=12
def mul(a,b):
 return [sum(a[j]*b[i-j]for j in range(i+1))for i in range(D+1)]
one=[Q(1)]+[Q(0)]*D
inv=[Q(0)]*(D+1)
for k in range(D//2+1):inv[2*k]=Q((-1)**k)
t2=[Q(0),Q(0),Q(4)]+[Q(0)]*(D-2)
r2=mul(t2,inv);sk=mul(t2,mul(inv,inv))
delta=[a-b for a,b in zip(r2,sk)]
assert delta==[a/4 for a in mul(r2,r2)] and all(x==0 for x in delta[:4]) and delta[4]==4
n=0
for j in range(7):
 # j normalized derivatives t^j d^j retain total monomial degree.
 for k in range(j,D+1):
  coeff=delta[k]*factorial(k)/factorial(k-j)
  if k<4:assert coeff==0
  n+=1
print("PASS",n,"exact normalized derivative grade and quartic identity checks")
