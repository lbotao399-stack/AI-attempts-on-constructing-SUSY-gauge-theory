from itertools import permutations,product
import random
rng=random.Random(91)
ncheck=0
for N in (2,3,6,9):
 for _ in range(2000):
  perm=list(range(4));rng.shuffle(perm)
  sg=[rng.choice((-1,1)) for _ in range(4)]
  t=[rng.randrange(-2*N,2*N) for _ in range(4)]
  x=[rng.randrange(N) for _ in range(4)]
  z=[rng.randrange(-3*N,3*N) for _ in range(4)]
  def s(v):return [sg[i]*v[perm[i]] for i in range(4)]
  def q(v):return [a//N for a in v]
  def wrap(v):return [a%N for a in v]
  def add(v,w):return [a+b for a,b in zip(v,w)]
  def fee(v):return (-1)**(sum(v)%2)
  def f(v):return add(s(v),t)
  def wind(v,w):return fee(q(add(v,w)))
  def pay(v):return fee(q(f(v)))
  y=wrap(add(x,z));fx=wrap(f(x))
  assert wrap(f(y))==wrap(add(fx,s(z)))
  assert pay(x)*wind(fx,s(z))*pay(y)==wind(x,z)
  ncheck+=1
print(ncheck,'exact affine signed AP two-arm fee identities passed')
