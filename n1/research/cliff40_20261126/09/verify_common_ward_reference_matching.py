#!/usr/bin/env python3
"""Exact exterior common reference/forest average; finite algebra only."""
from pathlib import Path
from fractions import Fraction as F
from itertools import combinations
from random import Random
# Reuse unchanged pinned companion algebra definitions without rerunning its fixture.
code = Path(__file__).with_name('verify_doubled_ward_matching.py').read_text()
exec(compile(code.split('def run(n):')[0], 'verify_doubled_ward_matching.py', 'exec'))
rng=Random(208143)
count=0
for n in (2,4):
 for _ in range(25):
  e=6; p=[var(e+i) for i in range(n)]; v=[var(e+n+i) for i in range(n)]
  A=[[{} for j in range(n)] for i in range(n)]; G=[[{} for j in range(n)] for i in range(n)]
  for i in range(0,n,2):
   a=F(rng.randrange(1,6),rng.randrange(1,5));A[i][i+1]=E(a);A[i+1][i]=E(-a);G[i][i+1]=E(-1/a);G[i+1][i]=E(1/a)
  def skew():
   D=[[{} for j in range(n)] for i in range(n)]
   for i,j in combinations(range(n),2):
    D[i][j]=add(*(scale(mon(ab),F(rng.randrange(-2,3),4)) for ab in combinations(range(4),2)))
    D[j][i]=scale(D[i][j],-1)
   return D
  D=skew(); b=[add(*(scale(var(a),F(rng.randrange(-2,3),3)) for a in range(4))) for _ in range(n)]
  o=[add(*(scale(var(a),F(rng.randrange(-2,3),3)) for a in range(4,6))) for _ in range(n)]
  j=[add(x,y) for x,y in zip(b,o)]
  N=I=ident(n); GD=mm(G,D)
  for k in range(1,4):I=scl(mm(I,GD),-1);N=plus(N,I)
  GC=mm(N,G)
  assert GC==scl(trans(GC),-1)
  ratio=scale(pf(plus(A,D)),1/pf(A)[0]); ref=mul(ratio,exp(quad(j,GC),e))
  pure=mul(ratio,exp(quad(b,GC),e)); cross=scale(add(*(mul(o[i],mul(GC[i][h],b[h])) for i in range(n) for h in range(n))),-1)
  mixed=exp(add(quad(o,GC),cross),e)
  assert ref==mul(pure,mixed)
  common=exp(add(quad(p,D),quad([add(x,y) for x,y in zip(j,v)],G)),e+2*n)
  direct={}; residual={}
  for k in range(3):
   d=skew(); w=add(*({rng.randrange(1<<(e+2*n)):F(rng.randrange(-3,4),5)} for _ in range(12)))
   old=exp(add(quad(p,plus(D,d)),quad([add(x,y) for x,y in zip(j,v)],G)),e+2*n)
   new=mul(exp(quad(p,d),e+2*n),w)
   assert mul(old,w)==mul(common,new)
   direct=add(direct,scale(diag(mul(old,w),n,e),F(k+1,6)))
   residual=add(residual,scale(new,F(k+1,6)))
   count+=1
  assert direct==diag(mul(common,residual),n,e)
print('PASS',count,'exact common-reference per-coat splits,',count//3,'weighted forest sums and pure-current mixed split controls')
