"""Exact polynomial continuum free check in pinned gamma/C convention."""
import sympy as s,itertools
import anomaly_readers as A
def mat(x):return s.Matrix([[int(v.real)+s.I*int(v.imag) for v in row] for row in x])
G=[mat(x) for x in A.B.G];Ci=mat(A.CI);T=[g*Ci for g in G];GF=[G[a]*G[b] for a,b in A.PLANES];P=s.Matrix(s.symbols('z0:4',real=True));r=(P.T*P)[0];slash=sum((P[i]*G[i] for i in range(4)),s.zeros(4));X=-slash*Ci # numerator of free P, denominator r²
F=s.zeros(6)
H=-2*r*s.eye(4)+8*P*P.T # Hessian numerator, denominator r³
for i,(a,b) in enumerate(A.PLANES):
 for j,(c,d) in enumerate(A.PLANES):
  F[i,j]=-int(b==d)*H[a,c]+int(b==c)*H[a,d]+int(a==d)*H[b,c]-int(a==c)*H[b,d]
J=[s.Matrix(6,4,lambda p,sp:sum(T[mu][1,d]*(GF[p]*G[mu])[1,sp] for mu in range(4))) for d in (2,3)]
Lam=s.Matrix(6,4,lambda p,sp:2*(GF[p]*Ci)[0,0] if sp==1 else -2*(GF[p]*Ci)[0,1] if sp==0 else 0)
# Sum F F and X X with color 3. Numerator denominator r^5, exact polynomials.
for d in range(2):
 N=3*sum(J[d][p,i]*F[p,q]*X[i,j]*Lam[q,j] for p,q,i,j in itertools.product(range(6),range(6),range(4),range(4)))
 assert s.expand(N)==0,(d,s.expand(N))
# Wick sign: B2(x)B1(y), x fields first; opposite-chirality pairings only.
BB=3*(-X[2,0]*X[3,1]+X[2,1]*X[3,0])
assert s.expand(BB+3*r)==0 # /r^4 = -3/r^3
assert all((X[i,j]==0) for i,j in itertools.product(range(4),repeat=2) if i//2==j//2)
for a,b,c,d in itertools.product(range(2),range(2),range(2,4),range(2,4)):
 assert s.expand(sum(T[mu][a,c]*T[mu][b,d] for mu in range(4))+2*Ci[a,b]*Ci[c,d])==0
# ∂_-dotβ B2B1 = 18 t z/r^4, from exact centered raw Wick sign.
for d in (2,3):
 x=s.expand(sum(T[mu][1,d]*s.diff(-3/r**3,P[mu]) for mu in range(4))-18*sum(T[mu][1,d]*P[mu] for mu in range(4))/r**4)
 assert s.simplify(x)==0
print('PASS exact symbolic Ward benchmark: free J_{- dotβ -} Λ+ zero, B2B1=-3/r³, derivative +18 t z/r⁴, Clifford Fierz and same chirality null. Overall κ² factor omitted.')
