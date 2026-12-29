#!/usr/bin/env python3
"""Ordinary connected two gauge-spin chain Cartan axes of S,Y0.
Independent weak cross-root diagnostic, not actual measured lattice receiver."""
from fractions import Fraction as F
from itertools import product
from collections import defaultdict
from math import factorial,comb
import sympy as sp
I=sp.I;E=sp.eye(2);Z=sp.zeros(2)
pauli=[sp.Matrix([[0,1],[1,0]]),sp.Matrix([[0,-I],[I,0]]),sp.diag(1,-1)]
gamma=[Z.row_join(-I*t).col_join((I*t).row_join(Z)) for t in pauli]+[Z.row_join(E).col_join(E.row_join(Z))]
n=(-I,-1,0,0);m=(0,0,I,-1)
GN=sum((a*g for a,g in zip(n,gamma)),sp.zeros(4))
GM=sum((a*g for a,g in zip(m,gamma)),sp.zeros(4))
for rho,g in enumerate(gamma):
 assert (g*GM)[2,2]==0 and (g*GN)[2,2]==2*n[rho]
 assert (g*GM)[3,3]==2*m[rho] and (g*GN)[3,3]==0
 assert (g*GM)[2,3]==2*n[rho] and (g*GN)[2,3]==0
 assert (g*GM)[3,2]==0 and (g*GN)[3,2]==2*m[rho]
IR=sp.Symbol("IR")
N,M,Pn,Pm,s=sp.symbols('N M Pn Pm s')
def Ppoly(a,b):
 out={}
 for i in range(a+1):
  for j in range(b+1):
   out[(i,a-i,j,b-j)]=F(comb(a,i)*comb(b,j)*factorial(i+j)*factorial(a+b-i-j),factorial(a+b+1)*factorial(a)*factorial(b))
 return out
def dp(P,ds):
 Q=dict(P)
 for end,dir in ds:
  idx={('x','n'):0,('y','n'):1,('x','m'):2,('y','m'):3}[end,dir]
  R=defaultdict(F)
  for ex,c in Q.items():
   if ex[idx]:
    e=list(ex);e[idx]-=1;R[tuple(e)]+=c*ex[idx]
  Q=dict(R)
 return {(ex[0],ex[2]):c for ex,c in Q.items()if not ex[1] and not ex[3]}
def line(P,ds):
 out=0
 for mask in product((0,1),repeat=len(ds)):
  rp=[v for i,v in enumerate(ds) if mask[i]]
  rl=[v for i,v in enumerate(ds) if not mask[i]]
  k=len(rl)
  if not k:
   # arbitrary common Lorentz-covariant polarized mixed x,y quadratic coefficient
   out+=IR*sum(dp(P,rp).values())*6
   continue
  log=(-1)**(k-1+sum(a=='y' for a,b in rl))*factorial(k-1)*2**k
  nn=sum(b=='n' for a,b in rl);mm=k-nn
  for (pn,pm),c in dp(P,rp).items():out+=sp.Rational(c)*log*N**nn*M**mm*Pn**pn*Pm**pm/s**k
 return sp.expand(out)
def deriv(P,d):
 return sp.diff(P,Pn)+2*N*sp.diff(P,s) if d=='n' else sp.diff(P,Pm)+2*M*sp.diff(P,s)
def lap_poly(P):
 return 2*(sp.diff(P,N,Pn)+sp.diff(P,M,Pm))
def inverse_laplacian(source):
 # Highest denominator cancels BEFORE convolution. Source=P3/s³+P1/s².
 p=sp.Poly(sp.expand(source*s**3),s)
 assert p.degree()<=1
 cubic=p.nth(0);lin=p.nth(1)
 if cubic:assert all(sum(k)==3 for k,c in sp.Poly(cubic,N,M,Pn,Pm).terms())
 if lin:assert all(sum(k)==1 for k,c in sp.Poly(lin,N,M,Pn,Pm).terms())
 lap=lap_poly(cubic)
 assert lap_poly(lin)==0 and lap_poly(lap)==0
 # -Δ(P3/s²)=16P3/s³-ΔP3/s²; -Δ(P1/s)=4P1/s²
 result=sp.expand(cubic/(16*s**2)+lap/(64*s)+lin/(4*s))
 # exact PDE coefficient identity, homogeneous locally integrable Coulomb convolution
 assert sp.expand((16*cubic/s**3-lap/s**2)/16+4*lap/(64*s**2)+4*lin/(4*s**2)-source)==0
 return result
def moment(nn,mm,pn,pm):
 if nn!=pn or mm!=pm:return F(0)
 d=1
 for i in range(nn+mm):d*=4+2*i
 return F(factorial(nn)*factorial(mm),d)
def avg(expr):
 P=sp.Poly(sp.expand(expr.subs(s,1)),N,M,Pn,Pm)
 return sp.expand(sum(c*moment(*k)for k,c in P.terms()))
def chain(h,i,a,b):
 P=Ppoly(a,b); j='m' if i=='p'else'n'
 A=line(P,[('x','n'),('y',j)])
 B=line(P,[('x','m'),('y',j)])
 # sum intermediate spin polarizations; outer y derivative factor2
 src=sp.expand(8*(1 if i=='p'else -1)*(M*A-N*B)/s**2)
 return sp.expand(deriv(inverse_laplacian(src),'n'if h=='p'else'm'))
def parity(seq):return (-1)**sum(seq[i]>seq[j]for i in range(len(seq))for j in range(i+1,len(seq)))
def coeff(u,v,order):
 acc=0
 for h in ['p','m']:
  spec='m'if h=='p'else'p'
  for soft,specjet in [(u,v),(v,u)]:
   se=(specjet[0]-(spec=='p'),specjet[1]-(spec=='m'))
   if min(se)<0:continue
   specpol=Pn**se[0]*Pm**se[1]/(factorial(se[0])*factorial(se[1]))
   for i in ['p','m']:
    ex=(soft[0]-(i=='p'),soft[1]-(i=='m'))
    if min(ex)<0:continue
    val=avg(chain(h,i,*ex)*specpol)
    outs=[soft,specjet]if h=='p'else [specjet,soft]
    odd=parity([order.index(z)for z in [*outs,(1,0),(0,1)]])
    acc+=odd*val
 return sp.expand(acc)
A=coeff((3,0),(0,3),[(0,1),(0,3),(1,0),(3,0)])
B=coeff((2,1),(1,2),[(0,1),(1,0),(1,2),(2,1)])
assert A==F(1,72) and B==F(1,24) # includes all odd signs and intermediate spin sum
# Chain color eps_{r b a} eps_{c b r}, a=c=0, two b colors.
def eps(a,b,c):
 if len({a,b,c})!=3:return 0
 return parity([a,b,c])
color=sum(eps(r,b,0)*eps(0,b,r)for b,r in product(range(3),repeat=2))
assert color==-2
# Odd chain contraction order: x1 eta_z crosses3, chi_z eta_w adjacent,
# soft chi_w reinserts across3; overall positive (single-line sign already in -2g).
assert (-1)**(3+0+3)==1
# two raw -2g factors, inner log -1/16π², outer gauge derivative scalar1/4π².
# 2 b assignments; raw-to-LLC product factor 1/64.
factor=F(4)*F(-1,16)*F(1,4)*color*2*F(1,64)
assert factor==F(1,256)
assert factor*A==F(1,18432)
assert factor*B==F(1,6144)
print('PASS connected ordinary chain (ΓB): extreme1/72, mixed1/24; IR terms cancel; exact harmonic inverse')
print('PASS normalized g²/(18432π⁴)=t²/18, g²/(6144π⁴)=t²/6 after independent calculation')
print('Scope: ordinary cross-root chain only, not original actual normalized closed SY receiver.')
