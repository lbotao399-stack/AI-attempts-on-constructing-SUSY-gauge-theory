"""Exact fixed-cutoff marker/representation/probability checks; no Monte Carlo.
The uniform signed bridge analytic argument is in midpoint_phase132.md.
"""
from fractions import Fraction as F
from hashlib import sha1
from itertools import product
from pathlib import Path
from random import Random
here=Path(__file__).resolve().parent
pins={
 'dense_annulus129.md':('r129_research','7c0ccf958c34e7de3eb66174c03c8835722dbfbc'),
 'dense_bridge129.md':('r129_research','34d939677164e4aa575f9c008763cc22d6a5e2ad'),
 'lift_mgf_candidate.md':('r107_research','e7c6b042fa24ed4d3bd7d59c7adb75302418b9c4'),
 'screw128.md':('r128_research','fa338596c6254e23c0c4b3b6bfc5e9ac7d80f94c'),
 'screw_density128.md':('r128_research','cfd2e8ce1e784267a3c4863f756fe414720a9cb5'),
 'dense_orbit130.md':('r130_research','2387c8c7e780e60bf45b1422bd8e43468b46aecf'),
}
for fn,(folder,h) in pins.items():
 p=next(p for p in (here/fn,here.parent/folder/fn) if p.is_file())
 b=p.read_bytes(); assert sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()==h,fn
def qm(a,b):
 a0,a1,a2,a3=a;b0,b1,b2,b3=b
 return (a0*b0-a1*b1-a2*b2-a3*b3,a0*b1+a1*b0+a2*b3-a3*b2,
         a0*b2-a1*b3+a2*b0+a3*b1,a0*b3+a1*b2-a2*b1+a3*b0)
def qi(a): return (a[0],-a[1],-a[2],-a[3])
basis=[tuple(int(i==j) for j in range(4)) for i in range(4)]
points=basis+[tuple(-v for v in a) for a in basis]
points+= [tuple(F(v,2) for v in s) for s in product((-1,1),repeat=4)]
rng=Random(1320); geo=lin=translations=0
for N in (4,6,8):
 sites=list(product(range(N),repeat=3))
 for tau in range(3):
  s,t=[i for i in range(3) if i!=tau]
  def add(x,i,j=1): return tuple((v+j*int(k==i))%N for k,v in enumerate(x))
  def face(x): return [((x,s),False),((add(x,s),t),False),
                       ((add(x,t),s),True),((x,t),True)]
  selected={(x,s) for x in sites if x[t]%2==0}
  sets={e:[] for e in selected}
  for x in sites:
   es={e for e,_ in face(x)}&selected
   assert len(es)==1
   sets[next(iter(es))].append(x);geo+=1
  assert len(selected)==len(sites)//2
  for e,ys in sets.items():
   assert len(ys)==2 and ys[0][tau]==ys[1][tau]==e[0][tau]
  U={(x,i):rng.choice(points) for x in sites for i in range(3)}
  def halftrace(x):
   a=(1,0,0,0)
   for e,inv in face(x):a=qm(a,qi(U[e]) if inv else U[e])
   return a[0]
  def marker():return sum((-1)**x[tau]*halftrace(x) for x in sites)
  for e,ys in list(sets.items())[::max(1,len(sets)//40)]:
   old=U[e]; pp=[]
   for x in ys:
    a=[]
    for q in basis:U[e]=q;a.append(halftrace(x))
    assert sum(v*v for v in a)==1;pp.append(a)
   a=[u+v for u,v in zip(*pp)]
   for q in points:
    U[e]=q; actual=[halftrace(x) for x in ys]
    assert actual==[sum(v*w for v,w in zip(x,q)) for x in pp]
    assert sum(actual)==sum(v*w for v,w in zip(a,q))
    if sum(v*v for v in a)<1:assert min(actual)<F(1,2)
    lin+=1
   U[e]=old
  z=marker();old=U.copy()
  for direction in range(3):
   U={(x,i):old[(add(x,direction),i)] for x in sites for i in range(3)}
   assert marker()==((-1)**int(direction==tau))*z;translations+=1
  U=old
# rational scaled Fejer odd harmonic coefficients: T_n parity and degree.
def pad(a,b):
 n=max(len(a),len(b));return a+[0]*(n-len(a)),b+[0]*(n-len(b))
def plus(a,b):
 a,b=pad(a,b);return [x+y for x,y in zip(a,b)]
T=[[1],[0,1]]
for n in range(2,91):T.append(plus([0]+[2*x for x in T[-1]],[-x for x in T[-2]]))
for m in range(1,91):
 P=[F(0)]*(m+1); w={j:F(m+1-abs(j),m+1) for j in range(-m,m+1)}
 # exact Laurent square kernel: |sum_(k=0..m)e^(iku)|²/(m+1)
 assert all(w[j]==F(sum(a-b==j for a in range(m+1) for b in range(m+1)),m+1) for j in w)
 for n in range(1,m+1,2):
  c=w[n]*F((-1)**((n-1)//2),n)
  for i,v in enumerate(T[n]):P[i]+=c*v
 assert all(P[i]==0 for i in range(0,len(P),2))

# All endpoint character labels in fundamental tensor: n±1.
U=[[1],[0,2]]
for n in range(2,51):U.append(plus([0]+[2*x for x in U[-1]],[-x for x in U[-2]]))
for n in range(50):
 lhs=[0]+[2*v for v in U[n]]
 rhs=U[n+1] if n==0 else plus(U[n-1],U[n+1])
 aa,bb=pad(lhs,rhs);assert aa==bb
# band limited perturbation: exact support costs and arbitrary directed shift
band=0
for N in (8,10,14):
 for j in range(80):
  n=[rng.randrange(40) for _ in range(N)]
  k=n.copy();deposits=rng.randrange(8)
  for _ in range(4*deposits):
   e=rng.randrange(N); k[e]=max(0,k[e]+rng.choice((-1,1)))
  C={i for i in range(N) if n[i]!=k[i]}
  assert len(C)<=4*deposits and sum(abs(a-b) for a,b in zip(n,k))<=4*deposits
  for d in range(1,N):
   O={i for i in range(N) if abs(n[i]-n[(i+d)%N])<=3}
   Z={i for i in range(N) if abs(k[i]-k[(i+d)%N])<=3}
   assert Z<=O|C|{(i-d)%N for i in C}
   assert len(Z)<=len(O)+2*len(C);band+=1
# L1 discarded mass and antipodal moments, exact rational
probs=0
for _ in range(300):
 mass=[rng.randrange(1,20) for _ in range(8)]
 p=[F(v,sum(mass)) for v in mass]
 q=[v*F(rng.randrange(1,11),10) for v in p];w=sum(q)
 assert sum(abs(a-b/w) for a,b in zip(p,q))/2<=1-w
 cos=[F(1),F(3,5),F(0),F(-3,5),F(-1),F(-3,5),F(0),F(3,5)]
 assert all(cos[(i+4)%8]==-cos[i] for i in range(8))
 for m in range(1,8):
  D=sum((1-c)**m*(p[i]+q[(i+4)%8]/w)/2 for i,c in enumerate(cos))
  assert D>=1-(2**m)*(1-w);probs+=1
# Triangular Fourier kernel identity: Fourier coefficients of uniform
# convolution are the exact triangle; variance density lower finite guards.
for k in range(1,101):
 weights=[F(k-abs(j),k*k) for j in range(-k+1,k)]
 assert sum(weights)==1
 assert all(weights[j+k-1]==F(sum(a-b==j for a in range(k) for b in range(k)),k*k) for j in range(-k+1,k))
print(f'PASS {len(pins)} original pins; {geo} true selected plaquette incidences, {lin} noncommuting quaternion directional tests, {translations} staggered translations; 90 exact Fejer kernels and odd Chebyshev polynomials, 50 fundamental PW recurrences, {band} roster shift-band checks, {probs} probability moment bounds, 100 triangular kernels.')
