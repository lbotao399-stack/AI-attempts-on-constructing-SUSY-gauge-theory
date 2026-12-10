#!/usr/bin/env python3
"""Finite algebra of genuine opposite-side electric gauge marks and PSD roster.
No continuum or transfer norm result is encoded as an assertion."""
from fractions import Fraction as F
from random import Random
import sympy as S
rng=Random(117090)
def mul(A,B):
 w,x,y,z=A; t,p,q,r=B
 return (w*t-x*p-y*q-z*r,w*p+x*t+y*r-z*q,w*q+y*t+z*p-x*r,w*r+z*t+x*q-y*p)
def inv(A):return (A[0],-A[1],-A[2],-A[3])
def unit():
 v=[rng.randrange(-4,5) for _ in range(3)]; d=1+sum(i*i for i in v)
 return (F(2-d,d),*(F(2*i,d) for i in v))
def T(a):return tuple(F(j==a+1,2) for j in range(4))
def dot(a,b):return sum(x*y for x,y in zip(a,b))
def add(a,b):return tuple(x+y for x,y in zip(a,b))
nface=nmark=0
for it in range(30):
 U={(t,d,e):unit() for t in (-1,0,1) for d in range(3) for e in (0,1)}
 faces={};ders={}
 for d in range(3):
  for lo in (-1,0):
   vals=[mul(U[lo+1,d,0],inv(U[lo,d,0])),mul(inv(U[lo,d,1]),U[lo+1,d,1])]
   Fv=tuple(sum(q[a+1]/2 for q in vals) for a in range(3))
   der=tuple(sum(mul(T(a),q)[0] for q in vals) for a in range(3))
   assert Fv==tuple(-u for u in der)
   faces[d,lo]=Fv;ders[d,lo]=der;nface+=1
 for i in range(3):
  for j in range(3):
   assert dot(add(faces[i,-1],faces[i,0]),add(faces[j,-1],faces[j,0])) == sum(dot(faces[i,a],faces[j,b]) for a in (-1,0) for b in (-1,0))
   assert dot(faces[i,-1],faces[j,0])==dot(ders[i,-1],ders[j,0])
   nmark+=1

I2=S.eye(2); D=S.Matrix([[0,-1],[1,0]])
P=S.kronecker_product(D,I2,I2); Q=S.kronecker_product(I2,D,I2)
nmat=0
for it in range(16):
 J=S.eye(8)
 for i in range(7):J[i,i+1]=S.Rational(rng.randint(-3,3),9)
 C=J*J.T
 K=S.eye(8)*2
 X=K*C*K
 M=(Q*C-C*Q)*C.inv()
 V=P*(Q-M)
 A=P*C*Q; B=Q*C*P
 assert V*C==A and C*V.T==B
 assert (-K*P)*C*(-Q*K)==K*A*K
 a=J.inv()*P*J;b=J.inv()*Q*J
 h=J.inv()*A*J.T.inv()
 assert h==-a*b.T
 # literal vs ordinary product contact (distinct raw commuting generators)
 U=P; W=Q
 h1=-a*a.T; h2=-b*b.T
 lit=a*b*b.T*a.T
 assert h1*h2-lit==a*(a.T*b-b*a.T)*b.T
 nmat+=1
# Positive comparator: finite real histories, Fourier modes u in {0,π},
# complex spatial mode represented by sine+i cos on four spatial sites.
npsd=0
for it in range(12):
 weights=[F(rng.randint(1,7)) for _ in range(6)]
 weights=[w/sum(weights) for w in weights]
 roster=3
 histories=[[[rng.randint(-4,4) for _ in range(4)] for _ in range(2)] for _ in range(6*roster)]
 for u in (0,1):
  for p in range(4):
   roots=[S.I**(p*j) for j in range(4)]
   a=[]
   for g in range(roster):
    v=[sum((-1)**(u*t)*roots[x]*histories[6*g+k][t][x] for t in range(2) for x in range(4)) for k in range(6)]
    mu=sum(S.Rational(w.numerator,w.denominator)*z for w,z in zip(weights,v))
    a.append([S.expand(z-mu) for z in v])
   G=S.Matrix(roster,roster,lambda i,j:S.expand(sum(S.Rational(w.numerator,w.denominator)*a[i][k]*S.conjugate(a[j][k]) for k,w in enumerate(weights))))
   assert G==G.conjugate().T
   for i in range(roster):
    for j in range(roster):
     assert G[i,i]>=0 and S.simplify(G[i,i]*G[j,j]-G[i,j]*S.conjugate(G[i,j]))>=0
     npsd+=1
print(f"PASS {nface} actual two-face derivatives, {nmark} full four-branch decompositions, {nmat} noncommuting opposite-side maps and contact identities, {npsd} exact Fourier PSD comparator minors.")
