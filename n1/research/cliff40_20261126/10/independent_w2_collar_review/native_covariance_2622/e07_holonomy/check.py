from itertools import product
from collections import Counter
from fractions import Fraction as F
from math import factorial,comb
import json
N=6; sites=list(product(range(N),repeat=3))
def p(x):return (x[0]*6+x[1])*6+x[2]
def st(x,j):y=list(x);y[j]=(y[j]+1)%N;return tuple(y)
def face(x,a,b):return frozenset((3*p(x)+a,3*p(st(x,a))+b,3*p(st(x,b))+a,3*p(x)+b))
fs=[face(x,a,b) for x in sites for a,b in ((0,1),(0,2),(1,2))]
s=set()
for i,P in enumerate(fs):
 for Q in fs[i:]:
  both=tuple(P&Q);dif=tuple(P^Q);B=[4*e+1 for e in dif]
  for mask in range(1<<len(both)):
   s.add(tuple(sorted(B+[4*e+2 for k,e in enumerate(both) if (mask>>k)&1])))
assert len(s)==221293
zero=(0,0,0);inc={3*p(zero)+a for a in range(3)}
for a in range(3):
 y=[0,0,0];y[a]=5;inc.add(3*p(y)+a)
assert len(inc)==6
active=0;assert active in inc
one=neg=away=0;poly=Counter();absdim=0
for r in s:
 st={v//4:v%4 for v in r}
 d=1;q=1;f,g=0,0
 for e,n in st.items():
  d*=(n+1)**2
  if e not in inc:q*=(n+1)**2
  elif n==1:f+=1;q*=4
  else:g+=1;q*=3
 absdim+=d
 if set(st).isdisjoint(inc):away+=d
 sign=(-1)**st.get(active,0)
 if sign<0:neg+=d
 poly[(f,g)]+=sign*q
power=Counter()
for (i,j),v in poly.items():
 assert i%2==0
 for k in range(j+1):power[i//2+k]+=v*comb(j,k)*4**k*(-1)**(j-k)
assert dict(power)=={0:13147134073,1:165977640,2:107264}
assert absdim==13649090977
assert away-neg-1>10**10
assert (F(7,4)**2)>3 # implies untouched AP temporal gap >1/8
assert F(1,2)*(F(7,10)-F(1,14))**2>F(1,16) and F(7,10)**2<F(1,2)
assert F(1,14)**2>F(1,216)
# native λ8 upper from the original I1(8)/4 exp(-8) series
K=64;z=F(4);I=z
for j in range(1,K+1):z*=F(16,j*(j+1));I+=z
ratio=F(16,(K+1)*(K+2));E=sum(F(8)**j/factorial(j) for j in range(K+1))
assert (I+z*ratio/(1-ratio))/(4*E)<F(34,1000)
assert F(34,1000)**648<F(1,10**951)
x=F(23,10)
assert sum(x**j/factorial(j) for j in range(41))+x**41/factorial(41)/(1-x/42)<10
assert 35*x>80
print(json.dumps(dict(status='PASS',physical_N=6,exact_conditional_unmarked_A_upper='1e-916',exact_conditional_B_over_A_lower='1e10',K_defect_cut='lambda^-648 exp(-48+32*u)',D_away=away,D_negative=neg,exact_BA_strict_coefficient=power[0]-1,PB_exact_polynomial_in_u_squared=dict(power),signed_pb_coefficients={f'{i},{j}':n for (i,j),n in sorted(poly.items())},full_thermal_A_B_measured=False),indent=2))
