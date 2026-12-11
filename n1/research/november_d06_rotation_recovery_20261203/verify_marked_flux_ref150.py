"""Independent exact marked Ward, AP bond and cell-flux arithmetic. Finite checks, not native probability estimates."""
from fractions import Fraction as Q
from itertools import product
from pathlib import Path
from hashlib import sha1
from random import Random
from sys import argv
src=Path(argv[1]) if len(argv)>1 else Path(__file__).resolve().parent
pins={
'native_angular_deformation.md':'f38e7df6f5869f622a0190f06e64ad4963336f31',
'native_stress_candidate111.md':'4bdf72ddcc85b10cab6873270fa63bec573754a5',
'compressed_gibbs_heatbath.md':'69cec95f49d52927e6a12e564e7cd27e2de68d43',
'near_angular_window.md':'42dd68ec970da91dcce4d638c9515416465b43cd',
'collective134.md':'97ad7d945335f44be0571344c4142ff9559f9e96',
'clip_entropy134.md':'910b34a068585baa255d1135b4571d86ac7204f4',
'covariant_translation_stress_dec09.md':'c0622959cf28b586e86b71bf18abdea4ca146998',
'actual_sobolev_r96_review.md':'2bd23678a515f096c9ea632c9e8154470646583c',
'actual_variance_endpoint.md':'fe2de8ad9142b770af4af3c92f6054351554e8e0'}
for n,h in pins.items():
 b=(src/n).read_bytes(); assert sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()==h,n

# Matrix polynomial trace, differentiated by a nilpotent multivariate
# Taylor ring (independently labelled directions, no commutative substitution).
rng=Random(150934)
n=3
Z=tuple(0 for _ in range(n*n)); I=tuple(int(i==j) for i in range(n) for j in range(n))
def plus(a,b): return tuple(x+y for x,y in zip(a,b))
def neg(a): return tuple(-x for x in a)
def prodm(a,b): return tuple(sum(a[i*n+k]*b[k*n+j] for k in range(n)) for i in range(n) for j in range(n))
def tr(a):return sum(a[i*n+i] for i in range(n))
def comm(a,b):return plus(prodm(a,b),neg(prodm(b,a)))
def sym():
 m=tuple(rng.randrange(-3,4) for _ in range(n*n))
 return tuple(m[i*n+j]+m[j*n+i] for i in range(n) for j in range(n))
def skew():
 m=tuple(rng.randrange(-3,4) for _ in range(n*n))
 return tuple(m[i*n+j]-m[j*n+i] for i in range(n) for j in range(n))
def jet(D,*dirs):
 # F= Tr(D^2 - 2 D^4 + D^6)/4, exact derivatives for a fixed even polynomial.
 k=len(dirs); aff={0:D,**{1<<j:v for j,v in enumerate(dirs)}}
 t={0:I}; out=0; target=(1<<k)-1
 for j in range(1,7):
  s={}
  for a,x in t.items():
   for b,y in aff.items():
    if a&b:continue
    c=a|b;s[c]=plus(s.get(c,Z),prodm(x,y))
  t=s
  if j in (2,4,6):out+=({2:1,4:-2,6:1}[j])*tr(t.get(target,Z))
 return Q(out,4)
for _ in range(24):
 D,YD,A=sym(),sym(),skew()
 P=tuple(int(i==j==0) for i in range(n) for j in range(n))
 W=tuple(int(i==j==1) for i in range(n) for j in range(n))
 L=plus(YD,comm(D,A)); cp=comm(P,A); cw=comm(W,A)
 yf=jet(D,YD); assert jet(D,L)==yf
 assert jet(D,L,P)+jet(D,cp)==jet(D,YD,P)
 assert jet(D,L,W)+jet(D,cw)==jet(D,YD,W)
 assert jet(D,L,P,W)+jet(D,cp,W)+jet(D,cw,P)==jet(D,YD,P,W)
 m,p=-jet(D,P),-jet(D,W)
 c1,c2=Q(rng.randrange(-3,4),2),Q(rng.randrange(-3,4),2)
 m-=c1;p-=c2
 ym,yp=-jet(D,YD,P),-jet(D,YD,W)
 ys,div=Q(rng.randrange(-5,6)),Q(rng.randrange(-5,6))
 a=ys-div-jet(D,L); divmu=div-ys+yf
 assert a==-divmu
 assert a*m+jet(D,L,P)==-(divmu*m+ym)-jet(D,cp)
 # Complete triple action source, including both overlapping mass/contact legs.
 M=m*p+jet(D,P,W)
 YM=ym*p+m*yp+jet(D,YD,P,W)
 tripl=a*M+jet(D,L,P)*p+jet(D,L,W)*m-jet(D,L,P,W)
 assert tripl==-(divmu*M+YM)-jet(D,cp)*p-jet(D,cw)*m+jet(D,cp,W)+jet(D,cw,P)

# Native AP nearest bond derivation with orthogonal real color transport
# and two-component skew C. This tests the Grassmann sign directly.
N=8
# Rational SO(3) rotators about third axis; not a gauge ensemble.
angles=[(Q(3,5),Q(4,5)),(Q(5,13),Q(12,13)),(Q(-7,25),Q(24,25))]
Ts=[]
for x in range(N):
 c,s=angles[x%3];mat=[[c,-s,0],[s,c,0],[0,0,1]]
 # AP seam sign in T_e; reverse uses transpose of signed transporter.
 sign=-1 if x==N-1 else 1
 Ts.append([[sign*t for t in row] for row in mat])
def idx(x,s,c):return x*6+s*3+c
def addterm(poly,i,j,val):
 if i==j:return
 if i>j: i,j,val=j,i,-val
 poly[i,j]=poly.get((i,j),0)+val
def comb(*items):
 p={}
 for poly,k in items:
  for (i,j),v in poly.items():addterm(p,i,j,k*v)
 return {k:v for k,v in p.items() if v!=0}
def mass(x):
 p={}
 for c in range(3): addterm(p,idx(x,0,c),idx(x,1,c),1)
 return p
def bond(x):
 p={};y=(x+1)%N
 for c,d in product(range(3),repeat=2):
  for s in range(2):
   addterm(p,idx(x,s,c),idx(y,1-s,d),Q((-1)**s,2)*Ts[x][c][d])
 return {k:v for k,v in p.items() if v}
def var(x,s,c):
 prev=(x-1)%N;y=(x+1)%N
 return [(idx(y,s,d),Q(1,2)*Ts[x][c][d]) for d in range(3)]+[(idx(prev,s,d),-Q(1,2)*Ts[prev][d][c]) for d in range(3)]
for x in range(N):
 p={};y=(x+1)%N;z=(x-1)%N
 for c in range(3):
  for i,v in var(x,0,c):addterm(p,i,idx(x,1,c),v)
  for j,v in var(x,1,c):addterm(p,idx(x,0,c),j,v)
 p={k:v for k,v in p.items() if v}
 assert p==comb((bond(x),1),(bond(z),-1))
 Gx=comb((mass(x),Q(1,2)),(mass(y),Q(1,2)),(bond(x),-1))
 Gz=comb((mass(z),Q(1,2)),(mass(x),Q(1,2)),(bond(z),-1))
 assert comb((mass(y),Q(1,2)),(mass(z),-Q(1,2)))==comb((p,1),(Gx,1),(Gz,-1))

# Cell-filter identity on arbitrary independent signed insertion data.
N=4; sites=list(product(range(N),repeat=4))
def shift(x,i,k):return x[:i]+((x[i]+k)%N,)+x[i+1:]
def shifts(x,eta):return tuple((a+b)%N for a,b in zip(x,eta))
def D(f,x,i):return Q(f(shift(x,i,1))-f(shift(x,i,-1)),2)
def H(f,x,except_i=None):
 offs=list(product(*[(0,) if i==except_i else (0,1) for i in range(4)]))
 return sum((Q(f(shifts(x,eta))) for eta in offs),Q(0))/len(offs)
V={(x,j):rng.randrange(-10,11) for x in sites for j in range(4)}
T={(x,i,j):rng.randrange(-10,11) for x in sites for i in range(4) for j in range(4)}
U={(x,i,j):H(lambda z:T[z,i,j],x,i) for x in sites for i in range(4) for j in range(4)}
S={(x,i,j):(U[x,i,j]+U[x,j,i])/2 for x in sites for i in range(4) for j in range(4)}
E={(x,i,j):(U[x,i,j]-U[x,j,i])/2 for x in sites for i in range(4) for j in range(4)}
J={(x,j):V[x,j]-sum(T[x,i,j]-T[shift(x,i,-1),i,j] for i in range(4)) for x in sites for j in range(4)}
eta={x:rng.randrange(-10,11) for x in sites}
for j in range(4):
 HJ={x:H(lambda z:J[z,j],x) for x in sites}
 B={x:H(lambda z:V[z,j],x)-sum(D(lambda z:E[z,i,j],x,i) for i in range(4)) for x in sites}
 for x in sites:assert HJ[x]==B[x]-sum(D(lambda z:S[z,i,j],x,i) for i in range(4))
 assert sum(eta[x]*HJ[x] for x in sites)==sum(eta[x]*B[x]+sum(D(lambda z:eta[z],x,i)*S[x,i,j] for i in range(4)) for x in sites)

# D6 exact moments and factor polynomial. Seventh moment nonzero.
d6={-3:-Q(1,60),-2:Q(3,20),-1:-Q(3,4),1:Q(3,4),2:-Q(3,20),3:Q(1,60)}
p={-2:Q(1,30),-1:-Q(3,10),0:Q(23,15),1:-Q(3,10),2:Q(1,30)}
assert all(d6.get(k,0)==(p.get(k-1,0)-p.get(k+1,0))/2 for k in range(-3,4))
assert [sum(w*k**a for k,w in d6.items()) for a in range(7)]==[0,1,0,0,0,0,0]
assert sum(w*k**7 for k,w in d6.items())==36
# derivative price Fourier ell1 a^4 r^-2, then physical a^-2 M.
assert 4-6==-2 and Q(1,3)+4*(-Q(1,12))==0 and -2+Q(6,2)==1
print('PASS 9 pinned inputs, 24 independent exact noncommuting complete marked two/three source jets, 8 AP Grassmann bond identities, 1024 cell-filter pointwise identities and 4 signed flux sums, exact D6 factor/moments and powers.')
