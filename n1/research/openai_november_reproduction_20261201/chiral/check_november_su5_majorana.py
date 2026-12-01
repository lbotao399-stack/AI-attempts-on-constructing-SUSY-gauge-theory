"""Nov chiral SU(5) trace and finite adjoint-Majorana source controls."""
from itertools import combinations, permutations
from random import Random
import sympy as S
rng=Random(20261115)
def wedge(U):
    ab=list(combinations(range(U.rows),2))
    return S.Matrix(len(ab),len(ab),lambda i,j:U.extract(ab[i],ab[j]).det())
def dwedge(X):
    n=X.rows
    ab=list(combinations(range(n),2))
    d=lambda i,j:int(i==j)
    return S.Matrix(len(ab),len(ab),lambda i,j:
      X[ab[i][0],ab[j][0]]*d(ab[i][1],ab[j][1])
      + d(ab[i][0],ab[j][0])*X[ab[i][1],ab[j][1]]
      - X[ab[i][0],ab[j][1]]*d(ab[i][1],ab[j][0])
      - d(ab[i][0],ab[j][1])*X[ab[i][1],ab[j][0]])
def amat(n):
    R=S.Matrix(n,n,lambda i,j:rng.randrange(-2,3)+S.I*rng.randrange(-2,3))
    T=R-R.conjugate().T
    return T-S.trace(T)*S.eye(n)/n
def eq(x,y=0):
    assert S.expand(x-y)==0
def cubic(X,Y,Z):
    return sum(S.expand(S.trace(a*b*c)) for a,b,c in permutations((X,Y,Z)))
for _ in range(6):
    X,Y,Z=(amat(5) for _ in range(3))
    U,V=dwedge(X),dwedge(Y)
    assert ((U*V-V*U)-dwedge(X*Y-Y*X)).applyfunc(S.expand)==S.zeros(10)
    eq(S.trace(U),0)
    eq(S.trace(U**2),3*S.trace(X**2))
    eq(S.trace(U**3),S.trace(X**3))
    eq(3*(S.trace(U**2)+S.trace((-X.T)**2)),12*S.trace(X**2))
    eq(3*(S.trace(U**3)+S.trace((-X.T)**3)),0)
    eq(cubic(U,V,dwedge(Z))+cubic(-X.T,-Y.T,-Z.T))
U=S.eye(5);U[:2,:2]=S.Matrix([[3,4],[-4,3]])/5
V=S.eye(5);V[1:3,1:3]=S.Matrix([[3,4*S.I],[4*S.I,3]])/5
assert wedge(U*V)==wedge(U)*wedge(V)
assert wedge(U).conjugate().T*wedge(U)==S.eye(10)
assert S.det(U)==S.det(V)==1
print("SU5: group wedge, six noncommuting Lie, quadratic/cubic and polarized cases pass")
# Concrete adjoint SU2 representation in complex traceless fundamental basis.
b=[S.Matrix([[0,1],[0,0]]),S.Matrix([[0,0],[1,0]]),S.diag(1,-1)]
def ad(X):
    cols=[]
    for e in b:
        L=X*e-e*X
        cols.append(S.Matrix([L[0,1],L[1,0],L[0,0]]))
    return S.Matrix.hstack(*cols)
for _ in range(8):
    X,Y,Z=(amat(2) for _ in range(3))
    A,B,C=ad(X),ad(Y),ad(Z)
    eq(S.trace(A*B),4*S.trace(X*Y))
    eq(S.trace(A**3))
    eq(cubic(A,B,C))
assert S.Rational(11,3)*2-S.Rational(2,3)*2==6
assert S.Rational(11,3)*5-S.Rational(2,3)*6==S.Rational(43,3)
print("SU2: adjoint quadratic factor 4, polarized cubic zero; one-Weyl coefficients 6 and 43/3")
def pf(A):
    n=A.rows
    if not n:
        return S.Integer(1)
    return sum((-1)**(i+1)*A[0,i]*pf(A.extract([j for j in range(1,n) if j!=i],[j for j in range(1,n) if j!=i])) for i in range(1,n))
def sign(I,J):
    return (-1)**sum(i>j for i in I for j in J)
def mul(a,b):
    c={}
    for I,v in a.items():
        for J,w in b.items():
            if not set(I)&set(J):
                K=tuple(sorted(I+J))
                c[K]=c.get(K,0)+sign(I,J)*v*w
    return {K:v for K,v in c.items() if v}
def source_poly(A):
    n=A.rows
    P={():1}
    # Every summand is even and nilpotent; products reproduce the exponential
    # including external Grassmann variables eta ordered before lambda.
    for i,j in combinations(range(n),2):
        P=mul(P,{():1,(n+i,n+j):A[i,j]})
    for i in range(n):
        P=mul(P,{():1,(i,n+i):1})
    L=tuple(range(n,2*n))
    return {tuple(i for i in K if i<n):v for K,v in P.items() if set(L)<=set(K)}
def check_sources(A):
    n=A.rows; Z=source_poly(A)
    for k in range(0,n+1,2):
        for I in combinations(range(n),k):
            J=[i for i in range(n) if i not in I]
            formula=(-1)**(k*(k-1)//2)*sign(I,J)*pf(A.extract(J,J))
            assert formula==Z.get(I,0)
    return Z
for n in (2,4,6,8):
    R=S.Matrix(n,n,lambda i,j:rng.randrange(-3,4))
    A=R-R.T
    check_sources(A)
    assert pf(A)**2 == A.det()
    D=S.Matrix(n//2,n//2,lambda i,j:rng.randrange(-4,5))
    O=S.zeros(n//2)
    C=S.BlockMatrix([[O,D],[-D.T,O]]).as_explicit()
    k=D.rows
    assert pf(C)==(-1)**(k*(k-1)//2)*D.det()
A=S.diag(S.zeros(2),S.Matrix([[0,3],[-3,0]]))
z=check_sources(A)
assert z.get((),0)==0 and z[(0,1)]==-3 and z[(0,1,2,3)]==1
print("Majorana: all even coefficients (2,4,6,8 modes), Pf square, Dirac double and explicit singular saturation pass")
# Integrate only fast Majorana variables and compare the *entire* effective
# source polynomial to its Schur expression, not merely the no-source factor.
# Order external eta, then slow variables, then fast variables.
def block_integrated(A,B,D):
    n=A.rows; m=D.rows; q=n+m
    K=S.BlockMatrix([[A,B],[-B.T,D]]).as_explicit()
    P={():1}
    for i,j in combinations(range(q),2):
        P=mul(P,{():1,(q+i,q+j):K[i,j]})
    for i in range(q):
        P=mul(P,{():1,(i,q+i):1})
    H=set(range(q+n,2*q))
    return {tuple(i for i in I if i not in H):v for I,v in P.items() if H<=set(I)}
for _ in range(9):
    n=2; m=4; q=n+m
    X=S.Matrix(n,n,lambda i,j:rng.randrange(-3,4)); A=X-X.T
    X=S.Matrix(m,m,lambda i,j:rng.randrange(-3,4)); D=X-X.T
    B=S.Matrix(n,m,lambda i,j:rng.randrange(-3,4))
    if D.det()==0:
        D=D+S.diag(S.Matrix([[0,9],[-9,0]]),S.Matrix([[0,11],[-11,0]]))
    R=D.inv()
    Aeff=A+B*R*B.T
    Y=R*B.T
    expected={():pf(D)}
    for i,j in combinations(range(n),2):
        expected=mul(expected,{():1,(q+i,q+j):Aeff[i,j]})
    for i,j in combinations(range(m),2):
        expected=mul(expected,{():1,(n+i,n+j):R[i,j]})
    for i in range(n):
        expected=mul(expected,{():1,(i,q+i):1})
        for j in range(m):
            expected=mul(expected,{():1,(n+j,q+i):Y[j,i]})
    assert block_integrated(A,B,D)==expected
print("Majorana block integration: nine complete source polynomials match Schur, mixed source shift, pure fast-source contact.")
