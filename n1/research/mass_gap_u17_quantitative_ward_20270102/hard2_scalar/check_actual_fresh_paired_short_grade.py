from fractions import Fraction as Q
import random
r=random.Random(927)
def mul(a,b):
  c=[Q(0)]*(len(a)+len(b)-1)
  for i,x in enumerate(a):
    for j,y in enumerate(b): c[i+j]+=x*y
  return c
for _ in range(1000):
  U=[Q(0),Q(r.randrange(-6,7),5)]+[Q(r.randrange(-9,10),10) for i in range(3)]
  tail=Q(1,10**5)
  V=[Q(0),U[1]+tail]+[Q(r.randrange(-9,10),10) for i in range(3)]
  m=[Q(0),tail]+[Q(r.randrange(-9,10),10) for i in range(3)]
  d=mul([x-y for x,y in zip(U,V)],[x+y for x,y in zip(U,V)])
  a,b=mul(U,U),mul(V,V)
  assert d==[x-y for x,y in zip(a,b)]
  F=[x/2 for x in d];M=[x/2 for x in mul(m,m)]
  assert F[:2]==M[:2]==[0,0]
  assert F[2]==(U[1]-V[1])*(U[1]+V[1])/2
  assert M[2]==tail**2/2
  for f in [F,M]:
    beta=Q(13,7);outer=Q(2,3)
    q=[-beta*outer*f[3],-beta*outer*f[4],-beta*outer*(f[2]+sum(f[5:]))]
    assert sum(q)==-beta*outer*sum(f)
print("PASS 1000 exact paired raw and mean Taylor/one-exponent grade identities")
