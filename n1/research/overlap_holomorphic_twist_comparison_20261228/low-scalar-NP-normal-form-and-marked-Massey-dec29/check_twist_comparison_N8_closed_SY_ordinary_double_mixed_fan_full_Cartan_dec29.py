#!/usr/bin/env python3
"""Ordinary independent cross-root double mixed spin-curvature fan.
Selected closed-SY raw Cartan component c2 c222 c1 c111, not full actual receiver."""
from fractions import Fraction as F
from itertools import product
from collections import defaultdict
from math import factorial
import sympy as s
I=s.I; E=s.eye(2); Z=s.zeros(2)
pauli=[s.Matrix([[0,1],[1,0]]),s.Matrix([[0,-I],[I,0]]),s.diag(1,-1)]
gamma=[Z.row_join(-I*t).col_join((I*t).row_join(Z)) for t in pauli]+[Z.row_join(E).col_join(E.row_join(Z))]
n=(-I,-1,0,0); m=(0,0,I,-1)
GN=sum((a*g for a,g in zip(n,gamma)),s.zeros(4))
GM=sum((a*g for a,g in zip(m,gamma)),s.zeros(4))
# All diagonal and crossed recipient polarizations, no assumed vanishing off-diagonals.
for rho,g in enumerate(gamma):
 assert (g*GM)[2,2]==0 and (g*GN)[2,2]==2*n[rho]
 assert (g*GM)[3,3]==2*m[rho] and (g*GN)[3,3]==0
 assert (g*GM)[2,3]==2*n[rho] and (g*GN)[2,3]==0
 assert (g*GM)[3,2]==0 and (g*GN)[3,2]==2*m[rho]
def dp(P,ds,direction):
 Q=dict(P)
 for endpoint,d in ds:
  if d!=direction:return {}
  R=defaultdict(F)
  for (a,b),c in Q.items():
   if endpoint=='x' and a:R[a-1,b]+=c*a
   if endpoint=='y' and b:R[a,b-1]+=c*b
  Q=dict(R)
 return {a:c for (a,b),c in Q.items() if b==0}
P2={(2,0):F(1,6),(1,1):F(1,6),(0,2):F(1,6)} # normalized pure dual-direction second jet
def line(P,direction,ds):
 out=defaultdict(F)
 for mask in product((0,1),repeat=len(ds)):
  rp=[v for i,v in enumerate(ds) if mask[i]]
  rl=[v for i,v in enumerate(ds) if not mask[i]]
  k=len(rl)
  if not k:
   assert not dp(P,rp,direction) # no smooth polynomial ambiguity survives both derivatives
   continue
  log=(-1)**(k-1+sum(a=='y' for a,b in rl))*factorial(k-1)*2**k
  N=sum(b=='n' for a,b in rl);M=k-N
  for j,c in dp(P,rp,direction).items():
   out[(N,M,j if direction=='n' else 0,j if direction=='m' else 0)]+=c*log
 return {k:v for k,v in out.items() if v}
def moment(N,M,Pn,Pm):
 if N!=Pn or M!=Pm:return F(0)
 d=1
 for i in range(N+M):d*=4+2*i
 return F(factorial(N)*factorial(M),d)
def prodavg(a,b):
 return sum(c*d*moment(*(i+j for i,j in zip(k1,k2))) for k1,c in a.items()for k2,d in b.items())
# Raw mixed F curvature coefficients +4g epsilon for ++ and -+, -4g for -- and +-,
# all times I=P2*[-log(s)/(16π²)]. Pair-product common scalar -g²/(16π⁴).
pp=line(P2,'n',[('x','n'),('y','m')])
mm=line(P2,'m',[('x','m'),('y','n')])
pm=line(P2,'m',[('x','n'),('y','n')])
mp=line(P2,'n',[('x','m'),('y','m')])
direct=prodavg(pp,mm);cross=prodavg(pm,mp)
assert direct==F(11,1080) and cross==F(1,1080)
def parity(seq):
 return (-1)**sum(seq[i]>seq[j]for i in range(len(seq))for j in range(i+1,len(seq)))
# target order [c2,c222,c1,c111]; direct [c111,c222,c1,c2], crossed [c222,c111,c1,c2].
assert parity([3,1,2,0])==-1 and parity([1,3,2,0])==1
# Abstract two-vertex Wick contraction: order [x1,x2,y1,y2,eta1,chi1,eta2,chi2].
# Pair x1-eta1 then x2-eta2, each crosses 3 odd letters; reinsert chi slots across 2 spectators each.
assert (-1)**(3+3+4)==1
def eps(a,b,c):
 if len({a,b,c})!=3:return 0
 return parity([a,b,c])
color=sum(eps(0,b,a)**2 for a in range(3)for b in range(3))
assert color==2
b_assignments=2
raw=F(1,16)*color*b_assignments*(direct-cross) # sign - times direct odd reversal -, cross +
# 4/rho² for S(x), B f²/64, 4/rho² for S(y), each output X=rho c_i/2.
conv=F(4*4,64*16); assert conv==F(1,64)
normalized=raw*conv
assert normalized==F(1,27648)
print('PASS ordinary independent fan: direct 11/1080, crossed 1/1080, color2, b-slots2, normalized g²/(27648π⁴)')
# Comparison only AFTER deriving ordinary result: primary formal fan coefficient 1/27 in t² units.
assert normalized==F(1,27*1024)
print('PASS agrees primary formal fan t²/27 on c2 c222 c1 c111. Not ΓB/full actual SY receiver.')
# Full Cartan fan also has mixed recipients c112,c122. Polarize P2 in two
# mutually null dual coordinates. The smooth homogeneous degree-two ambiguity,
# after one x and one y derivative, is a common mixed scalar IR by covariance.
IR=s.Symbol("IR")
from math import comb
def Ppoly(a,b):
 out={}
 for i in range(a+1):
  for j in range(b+1):
   out[(i,a-i,j,b-j)]=F(comb(a,i)*comb(b,j)*factorial(i+j)*factorial(a+b-i-j),factorial(a+b+1)*factorial(a)*factorial(b))
 return out
def dp2(P,ds):
 Q=dict(P)
 for end,dir in ds:
  idx={('x','n'):0,('y','n'):1,('x','m'):2,('y','m'):3}[end,dir]
  R=defaultdict(F)
  for ex,c in Q.items():
   if ex[idx]:
    e=list(ex);e[idx]-=1;R[tuple(e)]+=c*ex[idx]
  Q=dict(R)
 return {(ex[0],ex[2]):c for ex,c in Q.items()if not ex[1] and not ex[3]}
def line2(P,ds):
 out=defaultdict(F)
 for mask in product((0,1),repeat=len(ds)):
  rp=[v for i,v in enumerate(ds) if mask[i]]
  rl=[v for i,v in enumerate(ds) if not mask[i]]
  k=len(rl)
  if not k:
   out[(0,0,0,0)]+=IR*sum(dp2(P,rp).values())*6
   continue
  log=(-1)**(k-1+sum(a=='y' for a,b in rl))*factorial(k-1)*2**k
  N=sum(b=='n' for a,b in rl);M=k-N
  for (pn,pm),c in dp2(P,rp).items():out[(N,M,pn,pm)]+=c*log
 return {k:v for k,v in out.items() if v}
ds={('p','p'):[('x','n'),('y','m')],('m','m'):[('x','m'),('y','n')],('p','m'):[('x','n'),('y','n')],('m','p'):[('x','m'),('y','m')]}
# Target c2 c1 c122 c112; each emitted c derivative admits both spin polarizations.
u=(2,1);v=(1,2);order=[(0,1),(1,0),v,u]
acc=F(0)
for outs in [(u,v),(v,u)]:
 for i,j in product(['p','m'],repeat=2):
  ex1=(outs[0][0]-(i=='p'),outs[0][1]-(i=='m'))
  ex2=(outs[1][0]-(j=='p'),outs[1][1]-(j=='m'))
  a=line2(Ppoly(*ex1),ds['p',i]);b=line2(Ppoly(*ex2),ds['m',j])
  av=prodavg(a,b)
  polsign=(-1)**((i=='m')+(j=='m'))
  oddsign=parity([order.index(z)for z in [*outs,(1,0),(0,1)]])
  acc+=av*polsign*oddsign
assert s.expand(acc)==F(1,36)
assert s.expand(acc*raw/((direct-cross))*conv)==F(1,9216)
print('PASS mixed Cartan polarizations: all common polarized IR polynomial terms cancel; ordinary g²/(9216π⁴)=t²/9')
