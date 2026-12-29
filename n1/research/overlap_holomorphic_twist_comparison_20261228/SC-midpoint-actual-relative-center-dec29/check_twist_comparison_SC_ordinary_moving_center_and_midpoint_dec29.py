#!/usr/bin/env python3
"""Independent full ordinary cross-root SC tree in raw epsilon color convention."""
from fractions import Fraction as F
from itertools import product
from collections import defaultdict
from math import comb,factorial
from hashlib import sha256
import sympy as s
I=s.I; E=s.eye(2); Z=s.zeros(2)
pauli=[s.Matrix([[0,1],[1,0]]),s.Matrix([[0,-I],[I,0]]),s.diag(1,-1)]
gamma=[Z.row_join(-I*t).col_join((I*t).row_join(Z)) for t in pauli]+[Z.row_join(E).col_join(E.row_join(Z))]
n=(-I,-1,0,0);m=(0,0,I,-1)
GN=sum((a*g for a,g in zip(n,gamma)),s.zeros(4));GM=sum((a*g for a,g in zip(m,gamma)),s.zeros(4))
for rho,g in enumerate(gamma):
 assert (g*GM)[2,2]==0 and (g*GN)[2,2]==2*n[rho]
 assert (g*GM)[3,3]==2*m[rho] and (g*GN)[3,3]==0
 assert (g*GM)[2,3]==2*n[rho] and (g*GN)[2,3]==0
 assert (g*GM)[3,2]==0 and (g*GN)[3,2]==2*m[rho]
# raw normalization: S 4/rho_X², C 2/(8rho_X), three output spin rho_X/2.
assert F(4*2,8*8)==F(1,8)
# one mixed line ±4g times common log -1/(16pi²), including 1/8 conversion, gives ∓t.
assert F(4,16*8)==F(1,32)
# Ordinary polarized mixed gauge-spin line, two-endpoint plus b derivative.
def Ppoly(a,b):
 out={}
 for i in range(a+1):
  for j in range(b+1):
   out[(i,a-i,j,b-j)]=F(comb(a,i)*comb(b,j)*factorial(i+j)*factorial(a+b-i-j),factorial(a+b+1)*factorial(a)*factorial(b))
 return out
def Pambig(a,b):
 # all degree1 at x, degree2 at y polarized terms have one common IR coefficient.
 return {(i,a-i,j,b-j):F(comb(a,i)*comb(b,j),factorial(a)*factorial(b))
         for i in range(a+1) for j in range(b+1) if i+j==1}

def dp2(P,ds,theta):
 Q=dict(P)
 for end,dir in ds:
  idx={('x','n'):0,('y','n'):1,('x','m'):2,('y','m'):3}[end,dir]
  R=defaultdict(F)
  for ex,c in Q.items():
   if ex[idx]:
    e=list(ex);e[idx]-=1;R[tuple(e)]+=c*ex[idx]
  Q=dict(R)
 R=defaultdict(F)
 for ex,c in Q.items():
  R[ex[0]+ex[1],ex[2]+ex[3]]+=c*theta**(ex[0]+ex[2])*(theta-1)**(ex[1]+ex[3])
 return dict(R)
def line2(P,ds,theta):
 out=defaultdict(F)
 for mask in product((0,1),repeat=len(ds)):
  rp=[v for i,v in enumerate(ds) if mask[i]]
  rl=[v for i,v in enumerate(ds) if not mask[i]]
  k=len(rl)
  if not k:continue
  log=(-1)**(k-1+sum(a=='y' for a,b in rl))*factorial(k-1)*2**k
  N=sum(b=='n' for a,b in rl);M=k-N
  for (pn,pm),c in dp2(P,rp,theta).items():out[(N,M,pn,pm)]+=c*log
 return {k:v for k,v in out.items()if v}
def moment(N,M,pn,pm):
 if N!=pn or M!=pm:return F(0)
 d=1
 for i in range(N+M):d*=4+2*i
 return F(factorial(N)*factorial(M),d)

def avg(line,specx,specy,theta):
 a,b=specx; c,d=specy
 c0=theta**(a+b)*(theta-1)**(c+d)/factorial(a)/factorial(b)/factorial(c)/factorial(d)
 return c0*sum(v*moment(N,M,pn+a+c,pm+b+d) for (N,M,pn,pm),v in line.items())
def parity(seq):return (-1)**sum(a>b for i,a in enumerate(seq)for b in seq[i+1:])
def eps(a,b,c):return parity([a,b,c]) if len({a,b,c})==3 else 0
def lab(p,a,b,col):return (a+(p=='n'),b+(p=='m'),col)
dirs='nm';opp={'n':'m','m':'n'}

def run(theta):
 out=defaultdict(F);ir=defaultdict(F)
 for cpol in dirs:
  csg=1 if cpol=='n' else -1; bdir=opp[cpol]
  for hidx,hard in enumerate(dirs):
   surv=opp[hard]
   for emit in dirs:
    pref=-1 if emit=='n' else 1
    ds=[('x',hard),('y',opp[emit]),('y',bdir)]
    for ai in range(4):
     for bi in range(4-ai):
      for ak in range(4-ai-bi):
       for bk in range(4-ai-bi-ak):
        for aj in range(4-ai-bi-ak-bk):
         bj=3-ai-bi-ak-bk-aj
         eavg=avg(line2(Ppoly(aj,bj),ds,theta),(ai,bi),(ak,bk),theta)
         eir=sum(dp2(Pambig(aj,bj),ds,theta).values()) if aj+bj==3 else 0
         for sc,bc,ec in product(range(3),repeat=3):
          col=eps(ec,bc,sc)
          if not col:continue
          seq=[lab(surv,ai,bi,sc),lab(cpol,ak,bk,bc),lab(emit,aj,bj,ec)]
          if len(set(seq))<3:continue
          key=((),tuple(sorted(seq)))
          sign=csg*((-1)**hidx)*pref*col*parity(seq)
          out[key]+=sign*eavg;ir[key]+=sign*eir
 return {k:v for k,v in out.items()if v},{k:v for k,v in ir.items()if v}
# Compare independently derived raw output to pinned formal reference only now.
from pathlib import Path
raw=Path(__file__).with_name('check_twist_comparison_N10_formal_marked_Massey_benchmark_dec29.py').read_bytes()
assert sha256(raw).hexdigest()=='5efc073256b8145e04c9b20efb249fec2d7a06be4465d45b8d0f757b307506f8'
SRC=raw.decode()
# separate namespace to preserve ordinary polynomial
ns={}
exec(SRC.split('def degreechoose')[0],ns)
ref=ns['MC']


# Each monomial is polynomial degree <=3 in theta: the emitted total Taylor
# degree plus both spectator extra degrees is 3, and differentiation only lowers it.
for theta in [F(0),F(1,4),F(1,2),F(3,4),F(1)]:
 out,ir=run(theta);assert not ir
 r=-1+6*theta**2-4*theta**3
 assert out==ns['sc'](ref,r)
 print("center parameter",theta,"factor",r,"terms",len(out),"IR",len(ir))
# Four exact samples uniquely establish all coefficient polynomials degree<=3;
# the midpoint and fifth point are redundant checks.
print("PASS entire degree<=3 family m1_SC(theta)=(-1+6theta²-4theta³)*m1_SC(1)")
print("PASS symmetric midpoint and exchange-averaged endpoints zero; all IR terms cancel")
theta=s.Symbol('theta')
out,ir=run(theta)
out={k:s.expand(v)for k,v in out.items()if s.expand(v)!=0}
ir={k:s.expand(v)for k,v in ir.items()if s.expand(v)!=0}
assert not ir
assert set(out)==set(ref)
assert all(s.expand(v-(-1+6*theta**2-4*theta**3)*ref[k])==0 for k,v in out.items())
print("PASS symbolic expansion coefficient-by-coefficient")
