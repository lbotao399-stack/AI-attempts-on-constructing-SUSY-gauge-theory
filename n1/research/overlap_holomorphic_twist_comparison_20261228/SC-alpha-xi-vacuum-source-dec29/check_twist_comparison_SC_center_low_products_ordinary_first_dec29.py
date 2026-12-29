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


th=s.Symbol("theta")
def integ_theta(v):
 return s.integrate(s.expand(v),(th,F(1),F(1,2)))
def all_comp(n,k):
 if k==1:
  yield (n,);return
 for j in range(n+1):
  for rest in all_comp(n-j,k-1):yield (j,)+rest
def angle(line,spec,i):
 # spec list endpoints and (a,b), with extra factor u_i in dual coord
 pn0=int(i=='n');pm0=int(i=='m');c0=F(1)
 for end,a,b in spec:
  pn0+=a;pm0+=b
  fac=th if end=='x' else th-1
  c0*=fac**(a+b)/factorial(a)/factorial(b)
 return c0*sum(c*moment(N,M,pn+pn0,pm+pm0)for (N,M,pn,pm),c in line.items())
def color_odd(even,odd):
 if len(set(odd))!=len(odd):return None,0
 return (tuple(sorted(even)),tuple(sorted(odd))),parity(odd)
def labb(a,b,col,der):
 return (a+(der=='n'),b+(der=='m'),col)
def accumulate(out,case,i,cp,hard,emit,bh,bs,hardend,bend,sg,mult):
 # b_h extra derivative bh or '-' ; surviving b derivative bs or '-';
 # surviving spin polarization cp (for J,C case1/2) or opposite hard for SB.
 n_extra=2-int(bs!='-')
 ds=[(hardend,hard),(bend,opp[emit])]
 if bh!='-':ds.append((bend,bh))
 for alloc in all_comp(n_extra,6):
  ac,bc,ab,bb,ae,be=alloc
  line=line2(Ppoly(ae,be),ds,th)
  # spin spectator at opposite hard endpoint for JC, same hard endpoint for SB
  if case=='SB':
   spinend=hardend; bend0=bend
  else:
   spinend=bend; bend0=hardend
  coeff=integ_theta(angle(line,[(spinend,ac,bc),(bend0,ab,bb)],i))
  if not coeff:continue
  coeff=F(coeff)*mult*sg*(-1 if emit=='n' else 1)
  for sc,bc0,ec in product(range(3),repeat=3):
   col=eps(ec,bc0,sc)
   if not col:continue
   if case=='SB':
    spincol=sc;bcol=bc0
   else:
    spincol=bc0;bcol=sc
   key,psg=color_odd([labb(ab,bb,bcol,bs)],[lab(cp,ac,bc,spincol),lab(emit,ae,be,ec)])
   if key:out[key]+=coeff*col*psg
LJ=defaultdict(F);LB=defaultdict(F)
for i in dirs:
 for hard in dirs:
  for emit in dirs:
   # SB: p_i B=2 b b_i, contract either b or b_i
   for bh,bs in [(i,'-'),('-',i)]:
    sg=(-1)**(1-dirs.index(hard)) # emitted moved past S survivor
    accumulate(LB,'SB',i,opp[hard],hard,emit,bh,bs,'x','y',sg,2)
 # J_i at x, C at y: hard spin in J or C.
 for cp in dirs:
  csg=1 if cp=='n' else -1
  bdir=opp[cp]
  for emit in dirs:
   accumulate(LJ,'JC',i,cp,i,emit,bdir,'-','x','y',-csg,1)
   accumulate(LJ,'JC',i,i,cp,emit,'-',bdir,'y','x',csg,1)
LJ={k:v for k,v in LJ.items()if v};LB={k:v for k,v in LB.items()if v}
print("mixed-only LJ,LB sizes",len(LJ),len(LB))
from pathlib import Path
src0=Path("check_twist_comparison_N10_formal_marked_Massey_benchmark_dec29.py").read_bytes()
assert sha256(src0).hexdigest()=="5efc073256b8145e04c9b20efb249fec2d7a06be4465d45b8d0f757b307506f8"
src=src0.decode()
ns={};exec(src[:src.index('Y0=mul(B,S)')],ns)
globals().update({k:ns[k]for k in ['delta','add','sc','PA','PB','PC','r','solve','rank']})
Q=add(LJ,sc(LB,F(1,2)))
print("LJ basis",solve([PA,PB,PC],LJ))
print("LB basis",solve([PA,PB,PC],LB))
print("Q basis",solve([PA,PB,PC],Q),"δ size",len(delta(Q)))
LJbb=defaultdict(F)
for i,cp in product(dirs,repeat=2):
 csg=1 if cp=='n' else -1; bd=opp[cp]
 for alloc in all_comp(2,6):
  ax,bx,ay,by,ae,be=alloc
  l1=line2(Ppoly(ae,be),[('x','n'),('y','m'),('y',bd)],th)
  l2=line2(Ppoly(ae,be),[('x','m'),('y','n'),('y',bd)],th)
  coeff=integ_theta(angle(l1,[('x',ax,bx),('y',ay,by)],i)-angle(l2,[('x',ax,bx),('y',ay,by)],i))
  if not coeff:continue
  coeff=F(coeff)*csg
  for a,b,c in product(range(3),repeat=3):
   co=eps(a,b,c)
   if not co:continue
   key,sg=color_odd([(ae,be,c)],[lab(i,ax,bx,a),lab(cp,ay,by,b)])
   if key:LJbb[key]+=coeff*co*sg
LJbb={k:v for k,v in LJbb.items()if v}
print("LJ b-b basis",solve([PA,PB,PC],LJbb))
print("full Q basis",solve([PA,PB,PC],add(Q,LJbb)),"δ size",len(delta(add(Q,LJbb))))
K=add(sc(PA,F(-1,2)),PB,PC)
assert not delta(K)
assert add(LJ,LJbb)==sc(K,F(1,18))
assert LB==sc(K,F(1,9))
assert add(add(LJ,LJbb),sc(LB,F(1,2)))==sc(K,F(1,9))
print("PASS full ordinary first L_J=K/18, L_B=K/9, combined K/9 in t units; δ=0")
