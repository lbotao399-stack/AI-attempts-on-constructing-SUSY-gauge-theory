from itertools import product
N=36; ts=(6,8,16,18,28,30,32)
assert {((24-t)%N) for t in ts}==set(ts)
def add(x,d,n=1):return tuple((u+(i==d)*n)%N for i,u in enumerate(x))
def plaq(x,j):
 for k in range(4):
  if k!=j:
   yield x,min(j,k),max(j,k)
   yield add(x,k,-1),min(j,k),max(j,k)
# 3 native space coordinates are periodically even; dir index 2.
c={(t, *x) for t in ts for x in product(range(0,N,2),repeat=3)}
cpl=set()
for x in c:
 for q in plaq(x,2):
  assert q not in cpl;cpl.add(q)
assert len(c)==40824 and len(cpl)==6*len(c)
# Physical originally changed links (both exterior orientations).
F=[((t,1,0,0),0) for t in (24,35)]
F += [((t,x,0,0),1) for t in (11,12,13) for x in (34,35,0,1,2)]
F += [((2,18,17,18),2),((4,17,18,18),2),((22,18,17,18),2),((20,17,18,18),2)]
assert all(p not in cpl for x,j in F for p in plaq(x,j))
# Original raw Ward supports never reach any new center plaquette.
assert {p[0][0] for p in cpl}.isdisjoint({35,0,10,11,12,13})
print(len(c),'disjoint original link center coordinates;',len(cpl),'Wilson plaquettes; exact common factor [(1+exp(-96))/2]^40824')
