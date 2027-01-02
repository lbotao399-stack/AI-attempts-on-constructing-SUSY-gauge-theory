"""Exact native scalar residual and fixed-P ribbon action checks."""
from fractions import Fraction as F
from itertools import product
import random
# exact SU2 top coefficients, actual signed-mask alternatives
count=0
for s0 in range(401):
    s=F(s0,100); f=s-s*s/4
    for d in (F(1),F(1,2),F(1,16)):
      b=d/32
      Rprot=(1-d)*(s**3/16-s**4/128)
      for J,I in product((0,1),repeat=2):
        B=d*s/2+J*(1-d)*f/2+I*(1-d)*f*f/8
        R=s/2-B
        assert R==Rprot+(1-J)*(1-d)*f/2+(1-I)*(1-d)*f*f/8
        assert R>=Rprot>=0
        count+=1
# exact formal physical-coordinate wedge + contraction action, rank-one P
def add(a,b):
    c=dict(a)
    for k,v in b.items(): c[k]=c.get(k,F(0))+v
    return {k:v for k,v in c.items() if v}
def sc(x,a): return {k:x*v for k,v in a.items() if x*v}
def wedge(a,i):
    return {m|(1<<i):v*(-1)**((m&((1<<i)-1)).bit_count()) for m,v in a.items() if not m>>i&1}
def deriv(a,i):
    return {m^(1<<i):v*(-1)**((m&((1<<i)-1)).bit_count()) for m,v in a.items() if m>>i&1}
P=[[F(1,2),F(1,2)],[F(1,2),F(1,2)]]
Q=[[F(i==j)-P[i][j] for j in range(2)] for i in range(2)]
def cr(a,i):
    z=wedge(a,i)
    for j in range(2): z=add(z,sc(P[j][i],deriv(a,j+2)))
    return z
def an(a,i):
    z=wedge(a,i+2)
    for j in range(2): z=add(z,sc(Q[i][j],deriv(a,j)))
    return z
def norm(a,h): return sum(abs(v)*h**m.bit_count() for m,v in a.items())
rng=random.Random(422)
for _ in range(300):
    a={m:F(rng.randrange(-4,5),7) for m in range(16)}
    a={m:v for m,v in a.items() if v}
    for i,j in product(range(2),repeat=2):
      assert add(an(cr(a,j),i),cr(an(a,i),j))==sc(F(i==j),a)
      assert not add(cr(cr(a,j),i),cr(cr(a,i),j))
      assert not add(an(an(a,j),i),an(an(a,i),j))
      for h in (F(1),F(2),F(5)):
        assert norm(cr(a,i),h)<=(h+1/h)*norm(a,h)
        assert norm(an(a,i),h)<=(h+1/h)*norm(a,h)
      count+=1
print(f'{count} exact native scalar and physical indexed ribbon CAR/degree norm diagnostics PASS')
