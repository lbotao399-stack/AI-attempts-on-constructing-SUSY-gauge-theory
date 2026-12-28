#!/usr/bin/env python3
"""Independent noncommuting matrix-order review; finite algebra only."""
from fractions import Fraction as F
import json
def eye(n):return [[F(i==j) for j in range(n)] for i in range(n)]
def mm(a,b):return [[sum((a[i][k]*b[k][j] for k in range(len(b))),F(0)) for j in range(len(b[0]))] for i in range(len(a))]
def add(a,b):return [[x+y for x,y in zip(ar,br)] for ar,br in zip(a,b)]
def neg(a):return [[-x for x in ar] for ar in a]
def sub(a,b):return add(a,neg(b))
def inv(a):
 n=len(a);a=[row[:]+eye(n)[i] for i,row in enumerate(a)]
 for j in range(n):
  k=next(k for k in range(j,n) if a[k][j]);a[k],a[j]=a[j],a[k]
  f=a[j][j];a[j]=[x/f for x in a[j]]
  for k in range(n):
   if k!=j:
    f=a[k][j];a[k]=[x-f*y for x,y in zip(a[k],a[j])]
 return [row[n:] for row in a]
def block(a,rows,cols):return [[a[i][j] for j in cols] for i in rows]
D0=[[F(6 if i==j else 1 if j==i+1 else -1 if i==j+1 else 0) for j in range(6)] for i in range(6)]
e=[0,1];f=[4,5]
Ve=[[F(1,3),F(1,5)],[F(-1,7),F(1,4)]]
Vf=[[F(-1,3),F(1,9)],[F(1,11),F(1,2)]]
D=[row[:] for row in D0];De=[row[:] for row in D0];Df=[row[:] for row in D0]
for ii,i in enumerate(e):
 for jj,j in enumerate(e):D[i][j]+=Ve[ii][jj];De[i][j]+=Ve[ii][jj]
for ii,i in enumerate(f):
 for jj,j in enumerate(f):D[i][j]+=Vf[ii][jj];Df[i][j]+=Vf[ii][jj]
C0=inv(D0);C=inv(D);Ce=inv(De);Cf=inv(Df)
A=block(C0,e,e);B=block(C0,e,f);Bt=block(C0,f,e);Z=block(C0,f,f);X=block(C,e,f)
L=inv(add(eye(2),mm(A,Ve)));R=inv(add(eye(2),mm(Vf,Z)))
T=mm(Vf,inv(add(eye(2),mm(Z,Vf))))
anchor=mm(mm(L,B),R);rem=mm(mm(mm(mm(mm(L,B),T),Bt),Ve),X)
assert add(anchor,rem)==X
assert L==sub(eye(2),mm(block(Ce,e,e),Ve))
assert R==sub(eye(2),mm(Vf,block(Cf,f,f)))
wrongR=inv(add(eye(2),mm(Z,Vf)))
wrong_anchor=mm(mm(L,B),wrongR)
assert wrong_anchor!=anchor
assert add(wrong_anchor,rem)!=X
assert rem!=[[F(0)]*2 for _ in range(2)]
print(json.dumps({"block_Dyson_identity":"exact","left_inverse_order":"verified","right_inverse_order":"verified","noncommuting_wrong_order_negative_control":"detected","nonzero_remainder":True,"fixture_dimension":6,"physical_integral_evaluations":0,"scope":"finite generic matrix algebra only"},sort_keys=True))
