#!/usr/bin/env python3
"""Exact Clifford, displacement and quaternionic rank-one tower checks.

Finite algebra only; not a proof of spectral/continuum analytic inputs.
"""
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, product
from random import Random
from pathlib import Path
from importlib.util import spec_from_file_location, module_from_spec
spec=spec_from_file_location("index4check",Path(__file__).with_name("check_overlap_np_index_four_dec26.py"))
m=module_from_spec(spec);spec.loader.exec_module(m)
Z,U,I,add,neg,mul,cj,sm,mm,adj,ma,qmat=(getattr(m,n) for n in "Z U I add neg mul cj sm mm adj ma qmat".split())

def eye(n):return [[U if i==j else Z for j in range(n)] for i in range(n)]
def zeros(n):return [[Z]*n for _ in range(n)]
def scale(A,z):return [[mul(x,z) for x in row] for row in A]
def trace(A):return sm(A[i][i] for i in range(len(A)))
def kron(A,B):return [[mul(a,b) for a in ar for b in br] for ar in A for br in B]
def pf(A):
 n=len(A)
 assert all(A[i][j]==neg(A[j][i]) for i in range(n) for j in range(n))
 @lru_cache(None)
 def go(ids):
  if not ids:return U
  i=ids[0];v=Z
  for k,j in enumerate(ids[1:],1):
   x=mul(A[i][j],go(ids[1:k]+ids[k+1:]));v=add(v,x if k%2 else neg(x))
  return v
 return go(tuple(range(n)))
def det(A):
 n=len(A)
 @lru_cache(None)
 def go(cols):
  if not cols:return U
  i=n-len(cols);v=Z
  for k,j in enumerate(cols):
   x=mul(A[i][j],go(cols[:k]+cols[k+1:]));v=add(v,x if k%2==0 else neg(x))
  return v
 return go(tuple(range(n)))

def clifford():
 p1=[[Z,U],[U,Z]];p2=[[Z,neg(I)],[I,Z]];p3=[[U,Z],[Z,neg(U)]];e=eye(2)
 g=[kron(p1,e),kron(p2,e),kron(p3,p1),kron(p3,p2)]
 chi=eye(4)
 for a in g:chi=mm(chi,a)
 n=0
 for j,k in product(range(4),repeat=2):
  assert ma(mm(g[j],g[k]),mm(g[k],g[j]))==scale(eye(4),(2,0)) if j==k else ma(mm(g[j],g[k]),mm(g[k],g[j]))==zeros(4);n+=1
 for d in range(4):
  for word in product(range(4),repeat=d):
   A=chi
   for j in word:A=mm(A,g[j])
   assert trace(A)==Z;n+=1
 basis=g+[mm(g[i],g[j]) for i,j in combinations(range(4),2)]
 for i,j in product(range(10),repeat=2):
  assert trace(mm(adj(basis[i]),basis[j]))==((4,0) if i==j else Z);n+=1
 return n

def shiftorth():
 n=0
 for N in (3,4,5,6):
  all_disp={}
  for i,j in combinations(range(4),2):
   D={tuple(((s if k==i else t if k==j else 0)%N) for k in range(4)) for s,t in product((-1,1),repeat=2)}
   assert len(D)==4;n+=1
   assert not (D&set(all_disp));n+=1
   all_disp.update({x:(i,j) for x in D})
  assert len(all_disp)==24;n+=1
 # Rational bounds for improved integral and constants. ln2<7/10 (e^.7>2 using first 4 terms).
 assert 1+F(7,10)+F(7,10)**2/2+F(7,10)**3/6+F(7,10)**4/24>2;n+=1
 # pi>3.14 and pi<22/7; split formula 24/pi*(1+2ln2)+18.
 assert F(24,1)/F(314,100)*(1+2*F(7,10))+18<37;n+=1
 # For coarser no displacement orthogonality: 224/pi*(1+2ln2)+168.
 # tighter ln2<.694 via 1+x+...+x^5/5! >2.
 from math import factorial
 assert sum(F(694,1000)**i/factorial(i) for i in range(6))>2;n+=1
 assert F(224,1)/F(314,100)*(1+2*F(694,1000))+168<340;n+=1
 for a,b,log_upper,I_upper,coefficient in ((F(1,2),F(4,5),F(1),F(221,100),17),(F(3,5),F(9,10),F(23,25),F(1686,1000),13)):
  assert sum(log_upper**i/factorial(i) for i in range(6))>(a+b)/a;n+=1
  I1=sum(2/(1+F(i,100)**2)/(b+a*F(i,100)**2)**2 for i in range(100))/100
  I2=(log_upper/b**2-1/(b*(a+b)))/2
  assert I1+I2<I_upper;n+=1
  assert 24*(I1+I2)/F(314,100)<coefficient;n+=1
 return n

def qcolumns(qvectors):
 # complex lift of quaternionic dxd (vectors are lists of quaternions)
 d=len(qvectors);M=zeros(2*d)
 for j,u in enumerate(qvectors):
  for i,q in enumerate(u):
   b=qmat(q)
   for k,l in product(range(2),repeat=2):M[2*i+k][2*j+l]=b[k][l]
 return M

def rankone_mixed():
 rng=Random(301226);n=0
 for d in (2,4,6):
  for eps in (-1,1):
   C=zeros(2*d)
   for i in range(d):C[2*i][2*i+1]=(-eps,0);C[2*i+1][2*i]=(eps,0)
   base=pf(C);assert base==U;n+=1 # d even, phase +1
   for k in range(6):
    qs=[[tuple(rng.randint(-2,2) for _ in range(4)) for _ in range(d)] for _ in range(d)]
    if k%3==0:qs[-1]=qs[0][:] # exact dependent column
    M=qcolumns(qs);expected=det(M);assert expected[1]==0 and expected[0]>=0;n+=1
    terms=[]
    for j in range(d):
     two=[[r[2*j],r[2*j+1]] for r in M];terms.append(mm(two,adj(two)))
    val=Z
    for mask in range(1<<d):
     A=zeros(2*d)
     for j in range(d):
      if (mask>>j)&1:A=ma(A,terms[j])
     p=pf(mm(C,A));val=add(val,p if (d-mask.bit_count())%2==0 else neg(p))
    # independent Pf expansion of mixed coefficient vs Gaussian-integer determinant of columns
    assert val==expected;n+=1
 return n
if __name__=='__main__':
 a,b,c=clifford(),shiftorth(),rankone_mixed();print('PASS',a,'Clifford cancellation/orthogonality;',b,'shift and rational constants;',c,'rank-one mixed Pfaffian checks; total',a+b+c)
