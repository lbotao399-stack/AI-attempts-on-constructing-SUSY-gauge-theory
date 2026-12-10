"""Independent finite algebra/actual geometry of R130 reverse V audit."""
from collections import Counter, defaultdict
from fractions import Fraction as F
from hashlib import sha1
from itertools import product
from math import comb, factorial
from pathlib import Path
from random import Random

here=Path(__file__).resolve().parent
pins = {
 'r118_research/twocut118.md':'088349c41de0ce0723df2b5333bb0367c78a1885',
 'r118_research/literal_tail118.md':'1d9ccb18d5b4af6cdc54680daa4935c7cf584c08',
 'r120_research/walk_review120.md':'a31903ce13dab6bb1358424e3855be3d73d40577',
 'r121_research/uniform121.md':'73493c63424eb2c05b8146061e1a181f1db03e35',
 'r122_research/tilt_review122.md':'4c1fe0c77aad27cdc937b2d596404098ddaa6168',
 'r122_research/jsharp122.md':'962be0f7cb2ce90a5e599b1fa0300e14dcc9ffd0',
 'r122_research/polar122.md':'0bd69f540d55eb608aeaf3bc8b4e3733a8fcb72a',
 'r123_research/gate123.md':'c53d66161dbd8bcf0feae3b930ba43552916b1ed',
 'r123_research/gate_review123.md':'fddca38ad3e13e078cf9819f23bb36daf1997eb6',
 'r124_research/mask124.md':'b975373b025512b543e4e9449a160a1122cdaecc',
 'r124_research/mask_multigrade_review124.md':'56edbac90cdb813bd681d7c901b07170706f7af8',
 'r124_research/island124.md':'da3c8eb6d2d8d32edc139ccf0e060baea2f2407c',
 'r125_research/strands125.md':'34f68fa3a9b420319a654ae3f399dc33623df0fe',
 'r125_research/micro125.md':'e6f39233eddcac6db26e28be5fc7347e2538f7db',
 'r125_research/micro_review125.md':'d91d9b276f5078ab6c636a8e3a7e1c4a4c501572',
 'r125_research/fsum125.md':'3574ea0e2fa377bf45cc2790413b03ce811d15f9',
 'r126_research/angular_review126.md':'f065b187330deba2e3b4e93af2dc8c7ec7eea9db',
 'r126_research/strand_review126.md':'181ec226b1afcc4c7bd97fb7006abb72dbc461a3',
 'r126_research/clock126.md':'aad9083e3743290b66cdbf5f28c00be2fcf77dfd',
 'r126_research/clock_review126.md':'f526a89450acc68b9835e4c926135eed6ffd2a45',
 'r130_research/reverse_gate130.md':'bb4e1890ae2722e526f450ccc87bf512fe5fa3f3',
}
for path, pin in pins.items():
 p=here/Path(path).name
 if not p.is_file(): p=here.parent/path
 b=p.read_bytes()
 assert sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()==pin, path

# All numerical exponential comparisons certified by positive Taylor terms
# and a geometric enclosure of the remaining tail.
def eupper(x,k=24):
 assert 0<=x<k+2
 return sum(x**j/factorial(j) for j in range(k))+x**k/factorial(k)/(1-x/(k+1))
a=F(999,1000); q=F(99,100); t=F(127,1000); d=F(43,100)
g=(1+t)*F(101,100)**2/2
c=F(3,10000)
assert a*q-4*g*d>c
# Truncated layer-cake exponent for every 0<r<=d.
for j in range(1,1601):
 r=d*j/1600
 assert 4*g*r*r-a*q*r <= -c*r
assert 8*(1+1/t)*F(104,100)**2+64<F(141)
I=F(301,100)*eupper(F(188,1000))
assert I<F(364,100)
k=F(99,5);A0=141*k*k;B0=8*k
assert 2*I*eupper(F(1))/k < F(9995,10000)
assert 2*I*eupper(F(1))<20
p=5*F(13668,100000)*F(1001,1000)
T=F(108,1000000);h=F(1,10**9)
assert 0 < (A0+2*B0)*(T+h)/16 < F(376,1000)
assert p*eupper(F(377,1000))<1
# Separate R118 .14 and strict return charges are not multiplied by near p.
assert p/5<F(14,100)
assert F(14,100)*eupper(F(27,100))<F(185,1000)
assert (T+h)/8<F(1,2800) and k*(T+h)+F(1,1000)<F(3,100)
J=10**7
assert F(comb(J+1,4),10**12)>(J+2)**2
fee_cases=0
for m in [J+1, J+2, J+10, J+10**3, 10**8, 10**9, 10**10]:
 fee=F(comb(m,4),10**12)
 assert fee>(m+1)**2
 assert F((m+1)**3,(m-3)*(m+2)**2)>1
 fee_cases+=1
# Separate raw length summation for up to 5 actual anchored / endpoint-linked
# chains, do not sum arbitrary free start positions.
def comps(n,k):
 if k==1: yield (n,);return
 for a0 in range(n+1):
  for t0 in comps(n-a0,k-1):yield (a0,)+t0
def pathcount(l):return 1 if l==0 else 6*5**(l-1)
def prodint(xs):
 z=1
 for x in xs:z*=x
 return z
nb=0
for r in range(1,6):
 for ell in range(16):
  actual=sum(prodint(map(pathcount,cs)) for cs in comps(ell,r))
  assert actual<=F(6,5)**r *comb(ell+r-1,r-1)*5**ell
  nb+=1
# Re-expand each independent circle's square, bound all lower order terms
# without rationalizing beta^(-2/3): choose beta as a perfect cube.
rng=Random(13001); expansion=0
for u in [11,23,57,100,1000]:
 beta=u**3; b=F(1,u*u)
 for _ in range(55):
  A=[rng.randrange(0,100) for j in range(7)]
  D=[x+rng.randrange(0,100) for x in A]
  R=[k*x/beta+b for x in A]
  lhs=sum(141*beta*r*r+8*y*r for r,y in zip(R,D))
  lead=sum(A0*x*x+B0*x*y for x,y in zip(A,D))/beta
  rem=282*k*b*sum(A)+141*F(len(A),u)+8*b*sum(D)
  assert lhs==lead+rem
  assert sum(R)==k*sum(A)/beta+len(A)*b
  expansion+=1
# Exact noncommuting quaternion ordered-martingale algebra. The finite test
# checks the induced scalar mean and telescoping identities only, NOT the
# true MGF of the Wilson radial distribution.
def Qmul(a,b):
 w,x,y,z=a; W,X,Y,Z=b
 return (w*W-x*X-y*Y-z*Z,w*X+x*W+y*Z-z*Y,w*Y-x*Z+y*W+z*X,w*Z+x*Y-y*X+z*W)
def Qadd(a,b):return tuple(x+y for x,y in zip(a,b))
def Qneg(a):return tuple(-x for x in a)
def Qinv(a):return (a[0],-a[1],-a[2],-a[3])
def scale(a,c):return tuple(x*c for x in a)
I0=(F(1),F(0),F(0),F(0));zero=scale(I0,0);alpha=F(3,5)
qset=[]
for j in [1,2,3]:
 for s in [-1,1]:
  v=list(scale(I0,alpha));v[j]=s*F(4,5);qset.append(tuple(v))
 assert all(sum(x*x for x in a)==1 for a in qset)
m=zero
for a0 in qset:m=Qadd(m,a0)
assert scale(m,F(1,len(qset)))==scale(I0,alpha)
assert all(any(Qmul(a0,b0)!=Qmul(b0,a0) for b0 in qset) for a0 in qset)
mart=0
for n in range(1,5):
 for seq0 in product(qset,repeat=n):
  # inverse/reverse ordering preserves this artificial scalar mean.
  for seq in [seq0,tuple(Qinv(x) for x in reversed(seq0))]:
   current=I0; s=zero
   for i,G in enumerate(seq):
    delta=Qmul(current,Qadd(G,Qneg(scale(I0,alpha))))
    assert sum(x*x for x in delta)==sum(x*x for x in Qadd(G,Qneg(scale(I0,alpha))))
    s=Qadd(s,scale(delta,alpha**(n-i-1)))
    conditional=zero
    for H in qset:conditional=Qadd(conditional,Qmul(current,Qadd(H,Qneg(scale(I0,alpha)))))
    assert conditional==zero
    current=Qmul(current,G)
   assert Qadd(s,scale(I0,alpha**n))==current
   assert F(1)-alpha**n<=n*(F(1)-alpha)
   mart+=1
# Actual torus plaquette four-incidence on every oriented stored spatial link,
# and squared face accumulation via that incidence (arbitrary active edges).
def inc(x,d,N):
 z=list(x); z[d]=(z[d]+1)%N; return tuple(z)
incidence=0
for N in [4,6,10]:
 faces=[]; sites=list(product(range(N),repeat=3))
 for x in sites:
  for i in range(3):
   for j in range(i+1,3):
    face=((x,i),(inc(x,i,N),j),(inc(x,j,N),i),(x,j))
    assert len(set(face))==4; faces.append(face)
 counts=Counter(e for face in faces for e in face)
 assert len(counts)==3*N**3 and set(counts.values())=={4}
 for _ in range(8):
  values={e:F(rng.randrange(6),7) for e in counts}
  assert sum(sum(values[e] for e in f) for f in faces)==4*sum(values.values())
  assert sum(sum(values[e] for e in f)**2 for f in faces)<=16*sum(x*x for x in values.values())
  incidence+=1
# Exact cold detection loss, including all saturation, one/two absent
# template floors and independent maxima; use finite abstract maxima.
mask=0
for J0,U0,h0,T0 in [(2,50,3,10),(20,100,5,13),(80,200,7,17)]:
 for A,B in product(range(2*U0),repeat=2):
  grade=lambda x: 0 if x<h0 else min(x,U0)
  if grade(A)+grade(B)>=T0: continue
  assert A+B<=T0+h0
  assert (A+4*J0)+(B+4*J0)<=T0+h0+8*J0
  mask+=1
# Independent support-window test with real cubic walks: integer spin labels
# from duplicate closed squares and a duplicate open NB path (two terminals).
N=10; dirs=[(i,s) for i in range(3) for s in [-1,1]]
def hop(x,d):
 i,s=d; v=list(x);v[i]=(v[i]+s)%N;v=tuple(v)
 return v,(x,i) if s==1 else (v,i)
def walk(x,ds):
 r=[]
 for d in ds:
  x,e=hop(x,d);r.append(e)
 return r
def sample():
 origin=tuple(rng.randrange(N) for i in range(3))
 cycles=[]
 for _ in range(rng.randrange(7)):
  a0=rng.randrange(3);b0=rng.choice([i for i in range(3) if i!=a0]);s=rng.choice([-1,1]);t0=rng.choice([-1,1])
  loops=rng.randrange(1,24)
  sq=walk(origin,[(a0,s),(b0,t0),(a0,-s),(b0,-t0)])
  cycles.append(sq*loops)
 path=[];last=None
 for _ in range(rng.randrange(25)):
  d0=rng.choice([d for d in dirs if last is None or d!=(last[0],-last[1])]);path.append(d0);last=d0
 path=walk(origin,path)
 labels=Counter(e for C in cycles+[path] for e in C)
 windows=[tuple(C[(j+k)%len(C)] for k in range(4)) for C in cycles for j in range(len(C))]
 windows+= [tuple(path[j:j+4]) for j in range(0,len(path)-3,4)]
 assert all(len(set(w))==4 for w in windows)
 M=max([sum(labels[e] for e in w) for w in windows]+[0])
 L=sum(labels.values()); S=sum(x*x for x in labels.values())
 mx=max(labels.values(),default=0)
 assert S<=F(M,4)*L+3*mx
 return labels,M,L,S
strand=0
for _ in range(300):
 a1,M1,L1,S1=sample();a2,M2,L2,S2=sample()
 # For the +12 form use global template maxima >= every occupied label.
 M1=max(M1,max(a1.values(),default=0));M2=max(M2,max(a2.values(),default=0))
 assert S1<=F(M1+12,4)*L1 and S2<=F(M2+12,4)*L2
 C=sum(x*a2[e] for e,x in a1.items())
 cap=F((M1+M2+24)*(L1+L2),16)
 assert C<=cap and min(S1,S2)<=cap
 strand+=1
print(f'PASS {len(pins)} pins; 1600 layer/cost guards, {fee_cases} large-J cases, {nb} independent NB length counts, {expansion} exact radius decompositions, {mart} quaternion martingale/seam-order identities, {incidence} full torus incidence tests, {mask} floor/saturation cases, {strand} true cubic strand cross-spend rows.')
