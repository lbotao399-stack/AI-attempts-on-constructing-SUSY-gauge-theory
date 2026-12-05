#!/usr/bin/env python3
"""Exact coefficient replay; no claim to compute the original ensemble mean."""
import itertools as it
from functools import reduce
from sympy import Matrix, eye, zeros, I, Rational, LeviCivita

g = [
 Matrix([[0,0,0,-I],[0,0,-I,0],[0,I,0,0],[I,0,0,0]]),
 Matrix([[0,0,0,-1],[0,0,1,0],[0,1,0,0],[-1,0,0,0]]),
 Matrix([[0,0,-I,0],[0,0,0,I],[I,0,0,0],[0,-I,0,0]]),
 Matrix([[0,0,1,0],[0,0,0,1],[1,0,0,0],[0,1,0,0]]),
]
C=Matrix([[0,-1,0,0],[1,0,0,0],[0,0,0,1],[0,0,-1,0]])
chi=reduce(lambda a,b:a*b,g)
one=eye(4)
counts={}
def test(group, assertion):
 assert assertion, group
 counts[group]=counts.get(group,0)+1
test("donor",chi==Matrix.diag(1,1,-1,-1))
for i,j in it.product(range(4),repeat=2):
 test("donor",g[i]*g[j]+g[j]*g[i]==(2*one if i==j else zeros(4)))
for i in range(4):
 test("donor",g[i].T*C==-C*g[i])
for i in range(3):
 R=I*chi*g[i]
 test("reflection", R*R==one and R.det()==1 and R.T*C*R==C and R*chi*R==-chi)
 for j in range(4):
  test("reflection", R*g[j]*R==(-1 if i==j else 1)*g[j])
  # Exact H0=(3+4 i gamma_j), H²=25, so polarity H=H/5.
  H=chi*(3*one+4*I*g[j]); Hr=chi*(3*one+(-1 if i==j else 1)*4*I*g[j])
  ex=lambda A:A.applyfunc(lambda u:u.expand())
  test("overlap_reflection",ex(H*H)==25*one and ex(Hr+R*H*R)==zeros(4))
  test("overlap_reflection",ex((one+chi*Hr/5)/2-R*(one+chi*H/5)*R/2)==zeros(4))
 # Complete clover at its own base. A spatial reflection must give the
 # permutation of original words or that of their reversed inverse words.
 for j,k in it.combinations(range(1,5),2):
  W=[(j,k,-j,-k),(k,-j,-k,j),(-j,-k,j,k),(-k,j,k,-j)]
  pull={tuple(-v if abs(v)==i+1 else v for v in w) for w in W}
  expect={tuple(-v for v in w[::-1]) for w in W} if i+1 in (j,k) else set(W)
  test("clover_reflection",pull==expect)
planes=list(it.combinations(range(4),2))
for n in range(9):
 X=zeros(4);E=0;P=0
 for a in range(3):
  F=zeros(4)
  for p,(i,j) in enumerate(planes):
   v=((3*n+4*a+2*p)*(2*n+p+1))%17-8
   F[i,j]=v;F[j,i]=-v
  G=sum((F[i,j]*g[i]*g[j] for i,j in planes),zeros(4))
  X+=G*G
  E+=sum(F[i,j]**2 for i,j in planes)
  P+=sum(LeviCivita(*ijkl)*F[ijkl[0],ijkl[1]]*F[ijkl[2],ijkl[3]]
         for ijkl in it.permutations(range(4)))
 X=X.applyfunc(lambda u:u.expand())
 test("clifford_complete", X==-E*one+P*chi/4)
 test("contact_complete", -2*X==2*E*one-P*chi/2)

def wedge(d,e):
 o={}
 for a,x in d.items():
  for b,y in e.items():
   if a&b: continue
   s=sum((b&((1<<i)-1)).bit_count() for i in range(4) if (a>>i)&1)
   o[a|b]=o.get(a|b,0)+((-1)**s)*x*y
 return o
def lin(vals):return {1<<i:x for i,x in enumerate(vals)}
for entries in [(1,2,-3,4,5,-7),(1,2,3,0,0,0),(0,0,0,0,0,0),(5,0,0,0,0,-11)]:
 A=zeros(4);w={}
 for (i,j),v in zip(planes,entries):
  A[i,j]=v;A[j,i]=-v;w[(1<<i)|(1<<j)]=v
 exp={0:1,**w,15:wedge(w,w).get(15,0)/Rational(2)}
 D=C.inv()*A
 for i,k in it.product(range(4),repeat=2):
  actual=wedge(wedge(exp,lin(D.row(i))),lin(C.col(k))).get(15,0)
  test("berezin_current_first",actual==-(i==k)*exp[15])
  invorder=wedge(wedge(exp,lin(C.col(k))),lin(D.row(i))).get(15,0)
  test("berezin_reversed",invorder==(i==k)*exp[15])

# A site sum in Fourier is exact by geometric cancellation. Include
# individual AP half-integer modes whose dual product has integer label.
for N in [2,4,6,12,36]:
 for p2,q2 in [(1,1),(1,3),(1,2*N+1),(5,1-2*N),(5,5-4*N)]:
  k=(q2-p2)//2
  exponents=[(k*x)%N for x in range(N)]
  counts_by_character=[exponents.count(j) for j in range(N)]
  if k%N==0:
   test("fourier_alias",counts_by_character==[N]+[0]*(N-1))
  else:
   from math import gcd
   d=gcd(k,N)
   test("fourier_alias",counts_by_character==[d if j%d==0 else 0 for j in range(N)])
print(counts,"total",sum(counts.values()))

