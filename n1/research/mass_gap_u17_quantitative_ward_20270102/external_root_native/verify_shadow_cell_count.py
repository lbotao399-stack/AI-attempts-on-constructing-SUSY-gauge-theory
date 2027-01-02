from random import Random
from itertools import product
R=Random(41)
for L,M in [(3,2),(5,3),(7,4)]:
 N=L*M;c=(L-1)//2
 for _ in range(1000):
  x=[R.randrange(-3*N,3*N)for _ in range(4)]
  y=[R.randrange(-3*N,3*N)for _ in range(4)]
  p=lambda x:[(i-c+c)//L for i in x] # standard cell floor(x/L)
  assert sum(abs(a-b)for a,b in zip(p(x),p(y)))<=sum(abs(a-b)for a,b in zip(x,y))/L+4+1e-12
  d=[R.randrange(-M,M+1)for _ in range(4)]
  residue=[R.randrange(-c,c+1)for _ in range(4)]
  lift=[L*a+b for a,b in zip(d,residue)]
  assert sum(map(abs,lift))<=L*sum(map(abs,d))+2*L
  # each lifted residue fixes exactly one coarse root for each fine endpoint
  coarse=[R.randrange(M)for _ in range(4)]
  end=[(L*a+c+b)%N for a,b in zip(coarse,lift)]
  roots=[u for u in product(range(M),repeat=4)if [(L*a+c+b)%N for a,b in zip(u,lift)]==end]
  assert roots==[tuple(coarse)]
print('PASS 3000 actual centered coarse displacement/residue endpoint counts with lifted wrap.')
