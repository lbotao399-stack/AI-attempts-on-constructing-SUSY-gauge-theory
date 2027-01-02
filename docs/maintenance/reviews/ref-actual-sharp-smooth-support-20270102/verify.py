from itertools import product, combinations
from fractions import Fraction as F
count=0
for n in (2,3,4,5):
  N=2*n
  origin=(0,)*4
  def step(x,i):
    y=list(x); y[i]=(y[i]+1)%N; return tuple(y)
  def edge(x,i): return int(x==origin and i==0)
  f=[]
  for x in product(range(N), repeat=4):
    for i,j in combinations(range(4),2):
      p=edge(x,i)+edge(step(x,i),j)-edge(x,j)-edge(step(x,j),i)
      f.append(p); count+=1
  assert f.count(1)==3 and f.count(-1)==3 and f.count(0)==len(f)-6
  for x in product(range(n),repeat=4):
    y=tuple(2*a+1 for a in x)
    for i in range(4):
      assert edge(y,i)+edge(step(y,i),i)==0
      count+=1
# Exact polynomial clipping exponent bound, including arbitrary beta and kappa:
for t in (F(1,100),F(1,10),F(1,2)):
  for b in (F(1,8),F(1,4),F(7,16)):
    for k in range(1,100):
      r=t*(1+F(k,100))
      assert r*r/2-b*t*r >= (F(1,2)-b)*r*r >= (F(1,2)-b)*t*t
      for beta,kappa in ((F(8),F(0)),(F(7),F(2)),(F(100),F(-3))):
        zeta=beta+2*kappa
        clip=b*t*r
        # Exact cancellation of all common exponents except q and c' (which cancel separately).
        assert -zeta*clip-zeta*(r*r/2-clip)+kappa*r*r == -beta*r*r/2
        count+=1
print(f'{count} exact signed raw/fermion incidence and scalar exponent checks PASS')
