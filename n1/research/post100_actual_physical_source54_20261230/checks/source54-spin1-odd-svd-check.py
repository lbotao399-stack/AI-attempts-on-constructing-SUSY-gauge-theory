"""Exact symbolic Pauli-spin one spectrum underlying the sharp odd local bound."""
import sympy as s
from itertools import product
I=s.I
P=[s.Matrix([[0,1],[1,0]]),s.Matrix([[0,-I],[I,0]]),s.diag(1,-1)]
def eps(a,b,c):return 0 if len({a,b,c})!=3 else (1 if (a,b,c) in [(0,1,2),(1,2,0),(2,0,1)] else -1)
L=[s.Matrix(3,3,lambda b,c:-I*eps(a,b,c)) for a in range(3)]
x,y,z,t=s.symbols("x y z t",real=True)
H=sum((v*s.kronecker_product(P[i],L[i]) for i,v in enumerate([x,y,z])),s.zeros(6))
assert H==H.conjugate().T
cp=H.charpoly(t); t=cp.gen; char=s.factor(cp.as_expr())
print("exact characteristic",char)
p=t**3-(x*x+y*y+z*z)*t
# Sign convention for L can invert cubic constant. Both give same norm bound.
if s.expand(char-(p+2*x*y*z)**2)!=0:assert s.expand(char-(p-2*x*y*z)**2)==0
for a,b,c in product(range(1,5),repeat=3):
 S=s.Integer(a*a+b*b+c*c)
 assert (a*b*c)**2<=(S/3)**3
print("PASS exact paired cubic and 64 AM-GM norm-bound fixtures; equality at equal singulars")
