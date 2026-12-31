import sympy as s
from sympy import Matrix, Rational as R, eye, zeros, diag, kronecker_product as kron
w=s.symbols('w')
I=eye(3)
def rotation(q):
    a,b,c,d=map(s.Rational,q)
    assert a*a+b*b+c*c+d*d==1
    v=Matrix([b,c,d])
    X=Matrix([[0,-d,c],[d,0,-b],[-c,b,0]])
    return (a*a-v.dot(v))*I+2*v*v.T+2*a*X
def simp(M): return M.applyfunc(s.expand)
def zero(M): return simp(M)==zeros(*M.shape)
def aff(a,b): return a+w*(b-a)
r=[rotation(q) for q in [(R(3,5),R(4,5),0,0),(R(5,13),0,R(12,13),0),(R(8,17),0,0,R(15,17))]]
g=[rotation(q) for q in [(R(12,13),0,R(5,13),0),(R(3,5),0,0,R(4,5)),(R(15,17),R(8,17),0,0),(R(4,5),0,R(3,5),0)]]
assert all(U*U.T==I and U.det()==1 for U in r+g)
assert r[0]*r[1]!=r[1]*r[0]
P=simp(aff(I,r[0])*aff(I,r[1].T)*aff(I,r[2]))
# Declared positive orientations: 0->1, 2->1, 2->3. Reverse is separately interpolated transpose, not inverse.
gp=[aff(g[0]*g[1].T,g[0]*r[0]*g[1].T),
    aff(g[2]*g[1].T,g[2]*r[1]*g[1].T),
    aff(g[2]*g[3].T,g[2]*r[2]*g[3].T)]
Pg=simp(gp[0]*gp[1].T*gp[2])
assert zero(Pg-g[0]*P*g[3].T)
Cspin=diag(Matrix([[0,1],[-1,0]]),Matrix([[0,1],[-1,0]]))
Cc=kron(Cspin,I); Cf=diag(Cc,Cc)
Ic=eye(12)
def kernels(P):
    p=kron(eye(4),P)
    # toy open word, C-compatible endpoint-paired blocks, Q includes transporting endpoint 3 to root 0
    A=Matrix.vstack(Matrix.hstack(Ic,p),Matrix.hstack(p.T,2*Ic))
    Q=Matrix.hstack(R(3,5)*Ic,R(4,5)*p)
    assert zero(A*Cf-Cf*A.T)
    X=simp(-3*Cc+3*Cc*Q*A*Q.T)  # include physical bare retained term
    Y=simp(s.sqrt(3)*A*Q.T)      # eta^T Y chi
    Z=simp(-A*Cf.inv())          # eta contacts
    assert zero(X+X.T) and zero(Z+Z.T)
    # Canonical ordered Grassmann variables (chi, eta): +eta^T Y chi = -chi^T Y^T eta.
    K=Matrix.vstack(Matrix.hstack(X,-Y.T),Matrix.hstack(Y,Z))
    assert zero(K+K.T)
    return K
K=kernels(P)
Kg=kernels(Pg)
T=diag(kron(eye(4),g[0]),kron(eye(4),g[0]),kron(eye(4),g[3]))
assert zero(T.T*Kg*T-K)
maxdeg=max(s.degree(v,w) for v in K if v!=0)
def split(K):
    parts=[K.applyfunc(lambda e:s.expand(e).coeff(w,d)) for d in range(3)]
    rem=simp(K-sum((w**d*p for d,p in enumerate(parts)),zeros(*K.shape)))
    assert all(s.Poly(e,w).nth(d)==0 for e in rem for d in range(3))
    cubic=rem.applyfunc(lambda e:s.cancel(e/w**3))
    assert zero(K-sum((w**d*p for d,p in enumerate(parts)),zeros(*K.shape))-w**3*cubic)
    return parts,cubic
parts,cubic=split(K)
gparts,gcubic=split(Kg)
assert all(zero(T.T*b*T-a) for a,b in zip(parts,gparts))
assert zero(T.T*gcubic*T-cubic)
# Independent differentiation check at w=0
assert all(zero(K.diff(w,d).subs(w,0)/s.factorial(d)-parts[d]) for d in range(3))
# Nontrivial blocks low and high order, cubic survives.
print('max degree',maxdeg,'canonical independent coefficients',K.rows*(K.rows-1)//2)
for name,(i,j) in {'chi-chi':(slice(0,12),slice(0,12)),'eta-chi':(slice(12,36),slice(0,12)),'eta-eta':(slice(12,36),slice(12,36))}.items():
    block=K[i,j]
    print(name,'nonzero entries at orders 0,1,2 and cubic remainder:',*[sum(v!=0 for v in p[i,j]) for p in parts],sum(v!=0 for v in cubic[i,j]))
assert cubic!=zeros(*K.shape)
print('exact Taylor reconstruction, coefficientwise frame covariance: PASS')
# Negative control: replace interpolated reverse with inverse of interpolated forward.
def wrong(wv):
    return aff(I,r[0]).subs(w,wv)*aff(I,r[1]).subs(w,wv).inv()*aff(I,r[2]).subs(w,wv)
for wv in [0,1,R(1,2)]:
    D=P.subs(w,wv)-wrong(wv)
    print('reverse inverse negative control w=',wv,'difference squared HS norm',s.trace(D.T*D))
    assert (D==zeros(3))==(wv in [0,1])
