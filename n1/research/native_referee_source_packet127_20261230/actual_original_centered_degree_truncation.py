"""Actual original centered auxiliary box residue sums and exact physical remaining-letter degree truncation.
Finite small exact algebra audit; not physical gauge integration.
"""
from fractions import Fraction as F
from itertools import combinations
from random import Random
rng=Random(173)
for L in (3,5,9,27):
 box={i:F(1,L) for i in range(-(L-1)//2,(L-1)//2+1)}
 w={0:F(1)}
 for m in range(1,8):
  v={}
  for i,x in w.items():
   for j,y in box.items():v[i+j]=v.get(i+j,F(0))+x*y
  w=v
  assert sum(w.values())==1
  assert [sum(x for i,x in w.items() if i%L==r) for r in range(L)]==[F(1,L)]*L
print("PASS exact centered box residue mass L^-1, all L=3,5,9,27 and m=1..7: dimension4 product L^-4")
def accum(D,k,v):
 if v:D[k]=D.get(k,F(0))+v
def addD(A,B,s=1):
 D=A.copy()
 for k,v in B.items():accum(D,k,s*v)
 return {k:v for k,v in D.items() if v}
def mul(A,j):return {tuple(sorted(I+(j,))):v*(-1)**sum(i>j for i in I) for I,v in A.items() if j not in I}
def der(A,j):return {tuple(i for i in I if i!=j):v*(-1)**sum(i>j for i in I) for I,v in A.items() if j in I}
def op(A,x,y):
 D={}
 for j in range(len(x)):
  D=addD(D,der(A,j),x[j]);D=addD(D,mul(A,j),y[j])
 return D
def subst(A,S):
 D={}
 for I,v in A.items():
  R={():v}
  for j in I:
   T={}
   for i,row in enumerate(S):T=addD(T,mul(R,i),row[j])
   R=T
  D=addD(D,R)
 return D
def subsets(n):return [I for d in range(n+1) for I in combinations(range(n),d)]
def rnd(n):return [F(rng.randrange(-2,3),rng.randrange(1,4)) for _ in range(n)]
def clip(A,p,d):return {I:v for I,v in A.items() if len(I)<=p+d and len(I)%2==(p+d)%2}
checks=0
for _ in range(36):
 dims=[rng.randrange(2,7) for _ in range(4)]
 pstage=[rng.randrange(0,3) for _ in dims]
 final=rng.randrange(0,3)
 p=sum(pstage)
 A={I:v for I,v in zip(subsets(dims[0]),rnd(2**dims[0])) if v}
 B=clip(A,p,final)
 for j,n in enumerate(dims):
  for k in range(pstage[j]):
   x,y=rnd(n),rnd(n)
   p-=1
   A=op(A,x,y);B=clip(op(B,x,y),p,final)
  if j+1<len(dims):
   S=[rnd(n) for _ in range(dims[j+1])]
   if _%7==0:S=[[F(0)]*n for row in S]
   A=subst(A,S);B=clip(subst(B,S),p,final)
 assert {I:v for I,v in A.items() if len(I)==final}=={I:v for I,v in B.items() if len(I)==final}
 checks+=1
print("PASS",checks,"exact four-stage degree-truncated centered chronological coefficients, arbitrary initial full exterior polynomial, raw odd words, rectangular/singular transfers and final retained degrees 0..2")
