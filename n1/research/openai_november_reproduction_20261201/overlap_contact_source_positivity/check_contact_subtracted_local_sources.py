#!/usr/bin/env python3
"""Exact finite algebra replay; not lattice gauge integration."""
from fractions import Fraction as Q
from itertools import combinations, product
def m(n,f):return [[Q(f(i,j)) for j in range(n)] for i in range(n)]
def I(n):return m(n,lambda i,j:i==j)
def trn(A):return [list(v) for v in zip(*A)]
def add(A,B):return [[a+b for a,b in zip(x,y)]for x,y in zip(A,B)]
def scl(a,A):return [[a*x for x in y]for y in A]
def mul(A,B):
 T=trn(B);return [[sum(x*y for x,y in zip(a,b))for b in T]for a in A]
def inv(A):
 A=[r+s for r,s in zip(A,I(len(A)))];n=len(A)
 for i in range(n):
  j=next(j for j in range(i,n)if A[j][i]);A[i],A[j]=A[j],A[i]
  t=A[i][i];A[i]=[x/t for x in A[i]]
  for j in range(n):
   if i!=j:
    t=A[j][i];A[j]=[x-t*y for x,y in zip(A[j],A[i])]
 return [r[n:]for r in A]
def det(A):
 A=[r[:] for r in A]; v=Q(1);n=len(A)
 for i in range(n):
  j=next((j for j in range(i,n)if A[j][i]),None)
  if j is None:return Q(0)
  if j!=i:A[i],A[j]=A[j],A[i];v=-v
  v*=A[i][i]
  for j in range(i+1,n):
   t=A[j][i]/A[i][i]
   for k in range(i+1,n):A[j][k]-=t*A[i][k]
 return v
def pf(A):
 A=[r[:] for r in A]; v=Q(1);n=len(A)
 for i in range(0,n,2):
  j=next((j for j in range(i+1,n)if A[i][j]),None)
  if j is None:return Q(0)
  if j!=i+1:
   A[i+1],A[j]=A[j],A[i+1]
   for r in A:r[i+1],r[j]=r[j],r[i+1]
   v=-v
  a=A[i][i+1];v*=a
  for j in range(i+2,n):
   for k in range(j+1,n):
    A[j][k]-=(A[i][j]*A[i+1][k]-A[i][k]*A[i+1][j])/a
    A[k][j]=-A[j][k]
 return v
def sub(A,J):return [[A[i][j] for j in J]for i in J]
def block(A,B,C,D):return [a+b for a,b in zip(A,B)]+[c+d for c,d in zip(C,D)]
def bits(n):return tuple(product((0,1),repeat=n))
def degree(T,S):
 return sum((-1)**(sum(S)-sum(U))*T[U] for U in T if all(u<=s for u,s in zip(U,S)))
def one_case(D,chir,Js,mass,check):
 n=len(D);Z=m(n,lambda i,j:0);E=I(n);C=scl(-1,mul(Js,chir));U=scl(-1,C)
 Dm=add(scl(mass,E),scl(1-mass,D));vac=pf(mul(C,Dm));na=pf(U)
 check(na!=0 and vac>=0)
 vals={}
 for S in bits(n//2):
  B=m(n,lambda i,j:S[i//2] if i==j else 0);CB=mul(C,B)
  A=block(add(mul(C,Dm),CB),CB,CB,add(U,CB))
  check(trn(A)==scl(-1,A));v=pf(A)/na;vals[S]=v
  if vac:
   X=add(inv(Dm),scl(-1,E));check(v*v==vac*vac*det(add(E,mul(B,X))))
   p=[i for i in range(n)if S[i//2]]
   coff=Q(1)
   if p:coff=det(sub(X,p))
   check(coff>=0)
  check(v>=vac)
 for S in bits(n//2):
  co=degree(vals,S)
  check(co>=0)
  if vac:check(co*co==vac*vac*det(sub(add(inv(Dm),scl(-1,E)),[i for i in range(n)if S[i//2]])))
 check(vals[(1,)*(n//2)]==pf(C))
 if mass==0:
  for S in bits(n//2):
   if sum(S)%2:check(degree(vals,S)==0)
def main():
 total=0
 def check(p):
  nonlocal total
  assert p
  total+=1
 n=8;E=I(n);zero=m(4,lambda i,j:0)
 chir=m(n,lambda i,j:(1 if i<4 else -1) if i==j else 0)
 Js=m(n,lambda i,j:1 if i%2==0 and j==i+1 else -1 if i%2==1 and j==i-1 else 0)
 for k in range(8):
  T=[[k+1,2-k,0,2],[-2+k,k+1,-2,0],[3,1,k,1],[-1,3,-1,k]]
  T=[[Q(v)for v in r]for r in T]
  X=block(zero,T,scl(-1,trn(T)),zero)
  check(mul(X,Js)==mul(Js,X));check(mul(chir,X)==scl(-1,mul(X,chir)))
  D=inv(add(E,X))
  for mass in [Q(0),Q(1,7),Q(1,2)]:one_case(D,chir,Js,mass,check)
 for diag in [(0,0,0,0,1,1,1,1),(0,0,1,1,0,0,1,1),(0,)*8]:
  D=m(n,lambda i,j:diag[i] if i==j else 0)
  one_case(D,chir,Js,Q(0),check)
 print(f"{total} exact assertions; augmented Pfaffians, signs, contact, and saturated GW fixtures")
if __name__=="__main__":main()
