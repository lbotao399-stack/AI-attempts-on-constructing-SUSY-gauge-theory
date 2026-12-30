import sympy as s
from itertools import product
D=range(4); B=range(2); I=s.I
G=[s.Matrix([[0,0,0,-I],[0,0,-I,0],[0,I,0,0],[I,0,0,0]]),
s.Matrix([[0,0,0,-1],[0,0,1,0],[0,1,0,0],[-1,0,0,0]]),
s.Matrix([[0,0,-I,0],[0,0,0,I],[I,0,0,0],[0,-I,0,0]]),
s.Matrix([[0,0,1,0],[0,0,0,1],[1,0,0,0],[0,1,0,0]])]
C=G[3]*G[1]; Cinv=C.inv()
p=s.Matrix(s.symbols("p0:4")); v=s.Matrix([0,0,*s.symbols("v0:2")])
E=sum((p[i]*G[i]*v for i in D),s.zeros(4,1))
ep=s.Matrix([[0,-1],[1,0]])
T=[]
for a in B:
 T.append(sum(((p[mu]*(G[nu]*v)[a]-p[nu]*(G[mu]*v)[a])*G[mu]*G[nu]*Cinv for mu,nu in product(D,repeat=2) if mu<nu),s.zeros(4)))
ep=s.Matrix([[0,-1],[1,0]])
T=[]
for a in B:
 T.append(sum(((p[mu]*(G[nu]*v)[a]-p[nu]*(G[mu]*v)[a])*G[mu]*G[nu]*Cinv for mu,nu in product(D,repeat=2) if mu<nu),s.zeros(4)))
print("E",list(E))

for a,b,c in product(B,repeat=3):
 assert s.simplify(T[a][b,c]-ep[a,b]*E[c]-ep[a,c]*E[b])==0
f,g,h=s.symbols("f g h")
F=s.Matrix([[f,g],[g,h]])
for c,d in product(B,repeat=2):
 assert s.expand(sum(ep[a,b]*(F[b,c]*F[a,d]+F[b,d]*F[a,c]+F[c,d]*F[a,b]) for a,b in product(B,repeat=2)))==0
print("PASS actual PhysicalCharges(3) qF-plus EOM identity all 8 components; qW-plus curvature-square low spin projection identically zero (4 components).")
