from fractions import Fraction as F
from itertools import product
# exact inverse homogeneous identity on matrix algebra in a formal degree-two truncation.
def mul(a,b): return [[sum(x*y for x,y in zip(r,c)) for c in zip(*b)] for r in a]
def add(*a):return [[sum(r[i][j] for r in a) for j in range(2)] for i in range(2)]
def neg(a):return [[-x for x in r] for r in a]
I=[[F(1),F(0)],[F(0),F(1)]]
n=0
for a,b,c,d in product(range(-2,3),repeat=4):
 Z0=[[F(3),F(1)],[F(1),F(2)]];H=[[F(2,5),F(-1,5)],[F(-1,5),F(3,5)]]
 Z1=[[F(a),F(b)],[F(c),F(d)]]
 Z2=[[F(b),F(a)],[F(d),F(c)]]
 H1=neg(mul(mul(H,Z1),H))
 H2=add(mul(mul(mul(mul(H,Z1),H),Z1),H),neg(mul(mul(H,Z2),H)))
 assert mul(Z0,H)==I
 assert add(mul(Z0,H1),mul(Z1,H))==[[0,0],[0,0]]
 assert add(mul(Z0,H2),mul(Z1,H1),mul(Z2,H))==[[0,0],[0,0]]
 n+=1
# signed Laurent quotient exact numerical rational tests including negative exponents
for z in (F(2),F(3),F(1,2)):
 for k in range(-100,101):
  div=sum(z**i for i in range(k)) if k>=0 else -sum(z**i for i in range(k,0))
  assert (z-1)*div==z**k-1
  n+=1
print(n,'exact noncommutative inverse jets and true signed Laurent interval quotient diagnostics; PASS')
