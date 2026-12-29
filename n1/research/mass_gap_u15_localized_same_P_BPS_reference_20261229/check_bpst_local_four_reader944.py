"""Exact formal local reference algebra; no interacting or lattice claim."""
import sympy as S
I=S.I
p=(S.Matrix([[0,1],[1,0]]), S.Matrix([[0,-I],[I,0]]), S.diag(1,-1))
eps=S.Matrix([[0,1],[-1,0]])
x=S.symbols('x1:5',real=True)
y=S.symbols('y1:5',real=True)
def quat(v):
    a,b,c,d=v
    return S.Matrix([[d+I*c,b+I*a],[-b+I*a,d-I*c]])
X,Y=quat(x),quat(y)
assert all(S.simplify(s.T*eps*s+eps)==S.zeros(2) for s in p)
assert sum((s.H*s for s in p),S.zeros(2))==3*S.eye(2)
assert all(S.simplify(eps*s.conjugate()+s*eps)==S.zeros(2) for s in p)
assert S.simplify(eps*X.conjugate()-X*eps)==S.zeros(2)
assert S.simplify(X.H*X-sum(t*t for t in x)*S.eye(2))==S.zeros(2)
a,b=S.symbols('a b',real=True, positive=True)
A=S.eye(2)*a
L=A.row_join(b*X)
R=A.row_join(b*Y)
Hx=S.simplify(L.H*L); Hy=S.simplify(R.H*R)
assert S.expand(S.trace(Hx)*S.trace(Hy)/4-S.trace(Hx*Hy)/2-a*a*b*b*sum((xj-yj)**2 for xj,yj in zip(x,y)))==0
u,v=S.symbols('u v',real=True)
K=u*(L.T*eps*L)+v*(R.T*eps*R)
pf=K[0,1]*K[2,3]-K[0,2]*K[1,3]+K[0,3]*K[1,2]
assert S.expand(pf-u*v*a*a*b*b*sum((xj-yj)**2 for xj,yj in zip(x,y)))==0
assert S.simplify(L.col_join(R).det()-a*a*b*b*sum((xj-yj)**2 for xj,yj in zip(x,y)))==0
rho=S.symbols('rho',positive=True)
w=S.symbols('w',nonnegative=True)
i0=S.integrate(w/(w+rho**2)**4,(w,0,S.oo))*S.pi**2*rho**4
i2=S.integrate(w**2/(w+rho**2)**4,(w,0,S.oo))*S.pi**2*rho**4
assert S.simplify(i0-S.pi**2/6)==0
assert S.simplify(i2-S.pi**2*rho**2/3)==0
assert S.simplify(9*a*a*b*b).subs({a:S.sqrt(2)/S.pi,b:1/(S.pi*rho)})==18/(S.pi**4*rho**2)
print("PASS exact Pauli skew/Hermitian, Euclidean quaternion norm, symbolic mixed Pfaffian and determinant, two radial integrals and normalized coefficient")
