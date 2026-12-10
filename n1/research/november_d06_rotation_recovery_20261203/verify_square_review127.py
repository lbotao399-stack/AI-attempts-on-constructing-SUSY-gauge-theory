"""Independent word counts, compressed-row thresholds, and admissible crossing-grid extension."""
from fractions import Fraction as Q
from math import comb, factorial
from collections import Counter
from itertools import product, permutations
from functools import lru_cache
from pathlib import Path
from hashlib import sha1
here=Path(__file__).resolve().parent
for folder,n,sha in [('r123_research','path123.md','b56e24193e3bbef297c0a73a3e98905a9ca1f3e8'),('r125_research','mask125.md','5b0e94067ce5c1bd647d52a60b982f9344b58cbb'),('r126_research','dense126.md','730d5346b8f1f2f159bac1d3f6ddafef6a1b0d49'),('r127_research','square127.md','94157b0f08f3db8b9d7fa0cfb06e62f97a51b121')]:
 p=here/n
 if not p.exists():p=here.parent/folder/n
 x=p.read_bytes();assert sha1(f'blob {len(x)}\0'.encode()+x).hexdigest()==sha
@lru_cache(None)
def one(n,a):
 return comb(n,(n+a)//2) if abs(a)<=n and (n+a)%2==0 else 0
@lru_cache(None)
def two(n,b,c):
 # the two coordinates b+c,b-c each take independent signs for every planar step
 return one(n,b+c)*one(n,b-c)
@lru_cache(None)
def three(n,a,b,c):
 return sum(comb(n,i)*one(i,a)*two(n-i,b,c) for i in range(n+1))
N0=104; ds=(4,8,12,16)
W={key:[] for key in ['square','line','plane',*ds]}
classes=[(a,b,c,len(set(permutations((a,b,c))))*2**sum(i>0 for i in (a,b,c)))
         for a in range(16) for b in range(a+1) for c in range(b+1) if a+b+c<16]
for n in range(N0+1):
 W['square'].append(three(n,0,0,0)+2*three(n,1,0,0)+three(n,1,1,0))
 W['line'].append(sum(comb(n,i)*2**i*two(n-i,0,0) for i in range(n+1)))
 W['plane'].append(sum(comb(n,i)*4**(n-i)*one(i,0) for i in range(n+1)))
 near=Counter()
 for a,b,c,mul in classes:near[a+b+c]+=mul*three(n,a,b,c)
 for D in ds:W[D].append(6**n-sum(near[i] for i in range(D)))
 for a in ds:assert 0<=W[a][-1]<=6**n
b=Q('1.001');h=Q('.12500001')
def C(w):return (w+1/w)/2
table=[('1',4,'5.64','5.60','3.05'),('1',8,'7','6.94','3.41'),('1',16,'7.12','7.05','3.43'),
 ('1.1',12,'6.45','6.39','3.11'),('1.2',12,'5.89','5.83','2.84'),('1.35',12,'5.18','5.12','2.50'),
 ('1.50',16,'4.60','4.54','2.22'),('1.75',16,'3.80','3.72','1.83'),('2',16,'2.94','2.84','1.47')]
def coercive(v,u,m,R):
 x=b*Q(v);k=h*C(x)
 lo=(1-h*m*(C(x*Q(u))-C(x))*R)*(1-6*k)
 assert lo>Q(1,20000)
 assert lo-6*h*x*Q(u)*Q(2,10**6)>Q(1,100000)
def EV(k,x):return sum(k**i*y for i,y in enumerate(x))
for v,D,*U in table:
 x=b*Q(v);k=h*C(x);tail=(6*k)**105/(1-6*k);far=EV(k,W[D])
 for own,u,m in zip(('square','line','plane'),U,(2,2,4)):
  coercive(v,u,m,EV(k,W[own])+far+tail)
# Independent irregular torus fixtures with coexisting line, square and plane, including a seam square.
N=26; allv=list(product(range(N),repeat=3))
plane={(i,j,0) for i,j in product(range(N),repeat=2)}
line={(0,i,8) for i in range(N)}
square={(i,j,15) for i,j in product((25,0),(3,4))}
H=plane|line|square
samp=[('square',v) for v in square]+[('line',v) for v in sorted(line)[::4]]+[('plane',v) for v in sorted(plane)[::57]]
geom=0
for n in range(11):
 reachable=[(x,y,z,three(n,abs(x),abs(y),abs(z))) for x in range(-n,n+1) for y in range(-n,n+1) for z in range(-n,n+1) if abs(x)+abs(y)+abs(z)<=n]
 assert sum(w for _,_,_,w in reachable)==6**n
 for typ,pt in samp:
  total=sum(w for x,y,z,w in reachable if tuple((a+d)%N for a,d in zip(pt,(x,y,z))) in H)
  assert total<=W[typ][n]+W[4][n];geom+=1
# For crossing plane stacks calculate exact D-periodic aligned row coefficients in a different way:
# Markov chain on the unquotiented labelled D^3 cell, summing incoming neighbors (parallel bonds at D=2).
cross=((2,'2.26'),(3,'2.31'),(4,'2.33'),(6,'2.34'))
k=h*C(b);L=64
for D,u in cross:
 pts=list(product(range(D),repeat=3))
 L0={(0,0,0):1}; W0=[]
 for n in range(L+1):
  W0.append(sum(m for z,m in L0.items() if 0 in z))
  assert sum(L0.values())==6**n
  L0={z:sum(L0.get(tuple((t+(s if i==j else 0))%D for i,t in enumerate(z)),0)
    for j in range(3) for s in (-1,1)) for z in pts}
 R=EV(k,W0)+(6*k)**(L+1)/(1-6*k)
 coercive('1',u,6,R)
# Verify the one-coordinate layer-comb comparison on every start of short cycles with unequal gaps,
# using a Poissonized lazy discrete approximation to the cover heat kernel. Geometric extremization
# in the proof is continuous time; discrete *non-lazy odd-step* center dominance need not hold.
cal=0
for N in range(6,12):
 for D in (2,3,4):
  choices=[(i,m) for m in range(1,1<<N) for i in [tuple(j for j in range(N) if m>>j&1)]
   if min(((i[(r+1)%len(i)]-j)%N or N) for r,j in enumerate(i))>=D]
  for steps in (5,9):
   row=lambda n,r:sum(one(2*steps,2*(a-steps)) for a in range(2*steps+1) if (a-steps)%n==r)
   e=row(D,0)
   for s,_ in choices:
    for x in range(N):
     assert sum(row(N,(y-x)%N) for y in s)<=e;cal+=1
print(f'PASS 4 pins; alternative binomial three-axis walk counts 0..104, 27 mixed margins, {geom} true mixed seam-roster rows, 4 irregular crossing-stack rational certified margins, {cal} independent periodic-comb packing guards.')
