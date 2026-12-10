"""Exact source/eigenlabel, fixed-band and two-clock spend fixtures; no continuum simulator."""
from fractions import Fraction as F
from collections import Counter
from itertools import product
from pathlib import Path
from hashlib import sha1
from math import factorial
from random import Random
base=Path(__file__).resolve().parent.parent
pins={'r125_research/strands125.md':'34f68fa3a9b420319a654ae3f399dc33623df0fe','r125_research/fsum125.md':'3574ea0e2fa377bf45cc2790413b03ce811d15f9','r125_research/micro125.md':'e6f39233eddcac6db26e28be5fc7347e2538f7db','r124_research/mask124.md':'b975373b025512b543e4e9449a160a1122cdaecc','r123_research/gate123.md':'c53d66161dbd8bcf0feae3b930ba43552916b1ed'}
for p,h in pins.items():
 b=(base/p).read_bytes();assert sha1(f'blob {len(b)}\0'.encode()+b).hexdigest()==h
def elog(x,n=90):
 z=(F(x)-1)/(F(x)+1)
 low=2*sum(z**(2*j+1)/(2*j+1) for j in range(n))
 return low, low+2*z**(2*n+1)/((2*n+1)*(1-z*z))
def expub(x,n=32):return sum(x**k/factorial(k) for k in range(n))+x**n/factorial(n)/(1-x/(n+1))
lo,hi=elog(F(712,100))
th0,th1,h=F(796,10**7),F(964,10**7),F(1,10**9)
assert F(64320)*(th0+h)/16<F(3208,10**4)
assert (F(145)*F(199,10)**2+16*F(199,10))*(th1+h)/16<F(349,1000)
assert (th1+h)/8<F(1,2800) and 20*(th1+h)+F(1,1000)<F(3,100)
assert F(7,10)*expub(F(35,100))<1
assert 8*lo*th0>F(124,10**5) and 8*lo*th1>F(151,10**5)
def fee(d):return F(d*(d-1)*(d-2)*(d-3),24*10**8)
assert fee(200001)>(200002)**2
# d>=200001: fourth binomial term >=d^4/(192*10^8)>(d+1)^2.
assert F(200001**2,192*10**8)>F(200002,200001)**2
assert F(13668,100000)*F(101,100)<F(14,100)

# Exact native Ad Wilson trace around the same square n times.
# On each independent actual real link, chi_j(U1 U2 U3^-1 U4^-1)
# is entirely in ordinary SU(2) isotype j, also for inverse variables.
def qmul(a,b):
 w,x,y,z=a;W,X,Y,Z=b
 return(w*W-x*X-y*Y-z*Z,w*X+x*W+y*Z-z*Y,w*Y-x*Z+y*W+z*X,w*Z+x*Y-y*X+z*W)
def inv(q):return(q[0],-q[1],-q[2],-q[3])
def unit(q):
 assert sum(x*x for x in q)==1;return q
I=(F(1),F(0),F(0),F(0))
qs=[unit(tuple(map(F,q))) for q in [(0,1,0,0),(0,0,1,0),(F(1,2),F(1,2),F(1,2),F(1,2)),(F(3,5),F(4,5),0,0),(F(2,3),F(-1,3),F(2,3),0)]]
assert qmul(qs[2],qs[3])!=qmul(qs[3],qs[2])
def plaquette(i):
 a,b,c,d=[qs[(i+k)%5] for k in range(4)]
 return qmul(qmul(a,b),qmul(inv(c),inv(d)))
def chi(j,q):
 a,b=1,2*q[0]
 if j==0:return F(1)
 for k in range(2,2*j+1):a,b=b,2*q[0]*b-a
 return b
def leg(n,q):
 P=I
 for _ in range(n):P=qmul(P,q)
 raw=4*P[0]**2-1
 out=Counter({0:F(1)});out[n]+=chi(n,q);out[n-1]-=chi(n-1,q)
 assert sum(out.values())==raw
 return out
def group(d,J):
 g=Counter()
 for j,v in d.items():g[j if j>J else 0]+=v
 return g
nd=0
for k,n,m,J,floor,T in product(range(5),range(1,6),range(1,5),range(3),[1,5],[3,9,17]):
 A=leg(n,plaquette(k));B=leg(m,plaquette((k+2)%5));gA,gB=group(A,J),group(B,J)
 def det(j):return 4*j if 4*j>=floor else 0
 hot=sum(x*y for a,x in gA.items() for b,y in gB.items() if det(a)+det(b)>=T)
 bare=sum(x*y for a,x in A.items() for b,y in B.items() if det(a if a>J else 0)+det(b if b>J else 0)>=T)
 cold=sum(x*y for a,x in gA.items() for b,y in gB.items() if det(a)+det(b)<T)
 assert hot==bare and hot+cold==sum(A.values())*sum(B.values())
 nd+=1

# Viable strand profiles generated from integer multiplicities of actual oriented
# square loops, including coincident, adjacent and separated placements.
def face(x,y,z,axis):
 r=[x,y,z];s=r[:];t=r[:];u=r[:];a,b=axis
 s[a]+=1;t[a]+=1;t[b]+=1;u[b]+=1
 v=list(map(tuple,[r,s,t,u]))
 return [tuple(sorted((v[i],v[(i+1)%4]))) for i in range(4)]
faces=[face(x,0,0,t, ) for x in range(4) for t in [(0,1),(0,2),(1,2)]]
rng=Random(12617);nt=0
for k in range(3000):
 legs=[]; maxs=[];Ls=[];ups=[];J=rng.randrange(1,5)
 for i in range(2):
  a=Counter();used=[]
  for v in range(rng.randrange(7)):
   f=rng.choice(faces);n=rng.randrange(1,10);used.append(f)
   for e in f:a[e]+=n
  # Actual decomposing square test windows, possibly subset of all template maxima.
  M=max((sum(a[e] for e in f) for f in used),default=0)
  L=sum(a.values());S=sum(x*x for x in a.values())
  assert 4*S<=M*L
  d={e:x+rng.randrange(4) for e,x in a.items()}
  b={e:(v if v>J else min(J,d[e])) for e,v in a.items()}
  assert sum(z*z for z in b.values())-S<=2*J*sum(d.values())
  legs.append(a);Ls.append(L);maxs.append(M);ups.append((d,b))
 a,b=legs;m,n=Ls;A,B=maxs
 s=sum(j*j for j in a.values());t=sum(j*j for j in b.values());c=sum(a[e]*b[e] for e in a)
 cap=F((A+B)*(m+n),16)
 assert min(s,t)<=cap and c<=cap and c*c<=s*t
 la,lb=ups;ell=sum(la[0].values())+sum(lb[0].values())
 newc=sum(v*lb[1].get(e,0) for e,v in la[1].items())
 assert newc-c<=J*ell
 nt+=1
print(f'PASS {len(pins)} source pins; {nd} exact noncommuting two-clock SU(2) plaquette harmonic filters, {nt} true-strand and band-completion guards. gamma baseline={float(8*th0*lo):.12f}, enhanced={float(8*th1*lo):.12f}.')
