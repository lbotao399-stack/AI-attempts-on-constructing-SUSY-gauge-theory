"""Exact rectangular wave and raw/repaired stencil algebra diagnostics."""
from fractions import Fraction as F
from random import Random
from itertools import permutations
R=Random(20270102)
def mm(A,B):return [[sum(a*b for a,b in zip(row,col)) for col in zip(*B)] for row in A]
def diag(v):return [[v[i] if i==j else F(0) for j in range(len(v))] for i in range(len(v))]
def det(A):
 n=len(A); return sum((-1)**sum(p[i]>p[j] for i in range(n) for j in range(i+1,n))*prod([A[i][p[i]] for i in range(n)]) for p in permutations(range(n)))
def prod(xs):
 v=F(1)
 for x in xs:v*=x
 return v
def concat(A,B):return [a+b for a,b in zip(A,B)]
for k in range(300):
 w=F(R.randrange(1,10),R.randrange(1,10));s,t=[F(R.randrange(-8,9),7) for _ in range(2)]
 AF0=[[F(1),0,0,0],[0,F(1),0,0],[0,0,s,t]]
 AG0=[[s,0],[t,0],[0,F(1)]]
 AF=[[F(1),0,0,0],[0,F(1),0,0],[0,0,w*s,w*t]]
 AG=[[w*s,0],[w*t,0],[0,F(1)]]
 D=diag([F(1),F(1),w]);E=diag([w,1/w])
 assert AF==mm(D,AF0);assert AG==mm(mm(D,AG0),E)
 u=[[F(R.randrange(-8,9),11) for i in range(2)] for _ in range(4)]
 v=[[F(R.randrange(-8,9),11)] for _ in range(2)]
 fine=mm(AF0,u);out=det(concat(mm(AF,u),mm(AG,v)))
 assert out==w*det(concat(fine,mm(AG0,mm(E,v))))
 # Output one-particle coordinates from determinant against each test basis column.
 e0=[[F(1)],[F(0)]];e1=[[F(0)],[F(1)]]
 ket=[det(concat(fine,mm(AG0,e1))),-det(concat(fine,mm(AG0,e0)))]
 ket_z=[det(concat(mm(AF,u),mm(AG,e1))),-det(concat(mm(AF,u),mm(AG,e0)))]
 assert ket_z==[ket[0],w*w*ket[1]] # scalar w · E^-1
# Noncommuting ordered raw/repaired route telescope and exact extraction.
I=[[F(1),0],[0,F(1)]];U=[[F(3,5),F(-4,5)],[F(4,5),F(3,5)]];V=[[F(1),0],[0,F(-1)]]
assert mm(U,V)!=mm(V,U)
def plus(A,B):return [[x+y for x,y in zip(a,b)] for a,b in zip(A,B)]
def neg(A):return [[-x for x in a] for a in A]
def scale(z,A):return [[z*x for x in a] for a in A]
for k in range(300):
 a,b=[R.choice([I,U,V]) for _ in range(2)];c,d=[R.choice([I,U,V]) for _ in range(2)]
 TcW=mm(a,b);TcV=mm(c,d);TaV=scale(F(1,2),plus(TcV,mm(d,c)));z=F(R.randrange(-10,11),13)
 output=plus(scale(z,TaV),plus(scale(z,plus(TcW,neg(TcV))),scale(z,plus(TcV,neg(TaV)))))
 assert output==scale(z,TcW)
print('PASS 300 exact rectangular paired wave/ket multipliers and 300 noncommuting raw/repaired stencil splits')
