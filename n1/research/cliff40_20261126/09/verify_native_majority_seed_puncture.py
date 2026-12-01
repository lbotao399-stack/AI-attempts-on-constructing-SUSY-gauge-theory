from fractions import Fraction as Q
from itertools import product
import random
r=random.Random(2308)
def p(xs):
    a=Q(1)
    for x in xs:a*=x
    return a
n=0
for N in range(1,8):
 for _ in range(100):
    h=[Q(r.randrange(9),8) for i in range(N)]
    b=tuple(int(x<Q(1,2)) for x in h)
    m=[max(x,1-x) for x in h]
    assert min(m)>=Q(1,2)
    tt=Q(0); oo=Q(0); pp=Q(0)
    # signed K/source scalar test, independent allocation labels
    c=Q(r.randrange(-9,10),7)
    for a in product((0,1), repeat=N):
      w=p((1-x) if bit else x for x,bit in zip(h,a))
      M=p(1/y if bit==bb else 0 for y,bit,bb in zip(m,a,b))
      assert w*M==int(a==b)
      assert w<=p(m)
      tt+=w*M;oo+=w;pp+=c*w*M;n+=1
    assert tt==oo==1 and pp==c
print("majority changed-layout partition controls",n)
n=0
for N in range(1,5):
  for _ in range(200):
    h=[Q(r.randrange(13),12) for i in range(N)]
    ext=[r.randrange(2) for i in h]
    J={j for j in range(N) if r.randrange(2)}
    a=p((1-h[i]) if ext[i] else h[i] for i in range(N) if i not in J)
    b=Q(0)
    for inn in product((0,1),repeat=len(J)):
      bits=dict(zip(sorted(J),inn))
      b+=p((1-h[i]) if bits.get(i,ext[i]) else h[i] for i in range(N))
    assert a==b;n+=1
print("partial raw seed sum",n)
n=0
for h,d in product([Q(j,16) for j in range(17)],[Q(j,7) for j in range(-14,15)]):
 for a in (0,1):
  m=max(h,1-h); M=1/m if a==int(h<Q(1,2)) else Q(0)
  v=M-1
  assert -1<=v<=1
  if a==0 and h==1:assert v==0
  assert (1+d)*(1+v)==1+d+v+d*v
  assert abs(d+v+d*v)<=2*abs(d)+1
  n+=1
print("same warning grouped collision and amplitude",n)
n=0
for _ in range(300):
  F=set(r.sample(range(7),r.randrange(8)))
  items=[set(r.sample(range(7),r.randrange(1,4))) for j in range(5)]
  inv=[x&F for x in items]
  out={j for j in range(5) if r.randrange(2)}
  # actual nonzero K labels have nonempty inventory; real coverage and supports
  def valid(J):
    return all(inv[j] for j in J) and all(not(items[i]&items[j]) for i,j in product(J,J) if i<j) and set().union(*(inv[j] for j in J))==F
  candidates=[]
  for a in product((0,1),repeat=5):
    J={j for j,x in enumerate(a) if x}
    if valid(J):candidates.append(J)
  for J in candidates:
    ext=J&out;inner=J-out; req=F-set().union(*(inv[j] for j in ext))
    assert set().union(*(inv[j] for j in inner))==req
    if not req:assert not inner
    n+=1
print("compatible actual nonempty-inventory puncture controls",n)
