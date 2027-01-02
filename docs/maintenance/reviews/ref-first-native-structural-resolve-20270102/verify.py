from itertools import product,permutations
import random
r=random.Random(20270102)
def native_parent(x,L,M,cut):
 N=L*M
 mid=((x+2*N-1)//2)%N
 native=(mid-cut)%N
 return ((native+(L-1)//2)//L)%M
def signed(x,perm,sgn,pivot,n):
 y=[0]*4
 for i,j in enumerate(perm): y[j]=(pivot[j]+sgn[i]*(x[i]-pivot[i]))%n
 return y
def dist(a,b,M):return max(min((x-y)%M,(y-x)%M) for x,y in zip(a,b))
n=0
for L,M in [(3,2),(5,3),(7,4)]:
 N=L*M
 for perm in permutations(range(4)):
  for sg in product([-1,1],repeat=4):
   for _ in range(5):
    cutN=[r.randrange(N) for i in range(4)]
    pivot=[2*((x+1)%N)+1 for x in cutN]
    cutF=[r.randrange(2*N) for i in range(4)]
    x=[(r.randrange(2*N)+c)%(2*N) for c in cutF]
    p=[native_parent(t,L,M,c) for t,c in zip(signed(x,perm,sg,pivot,2*N),cutN)]
    for i in range(4):
     for a in [-1,1]:
      y=x[:];y[i]=(y[i]+a)%(2*N)
      p1=[native_parent(t,L,M,c) for t,c in zip(signed(y,perm,sg,pivot,2*N),cutN)]
      assert dist(p,p1,M)<=1;n+=1
# exact finite retained path support, repeated periodic endpoint
# source stays a term of sum; no numeric nonzero filter.
for side,R in [(2,1),(2,2),(3,2),(3,3)]:
 endpoints={}
 for z in product(range(-R,R+1),repeat=4):
  if sum(map(abs,z))<=R:
   x=tuple(v%side for v in z)
   endpoints.setdefault(x,[]).append(z)
 for x in product(range(side),repeat=4):
  expected=any(sum(map(abs,z))<=R and tuple(v%side for v in z)==x for z in product(range(-R,R+1),repeat=4))
  assert (x in endpoints)==expected;n+=1
  if x in endpoints:
   assert all(sum(map(abs,z))<=R for z in endpoints[x])
print('PASS:',n,'exact signed periodic parent steps and retained support checks')
