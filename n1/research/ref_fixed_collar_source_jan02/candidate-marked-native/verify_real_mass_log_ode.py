import itertools
import sympy as s
d=4; D=2**d; I=s.eye(D); Z=s.zeros(D)
J=s.diag(s.Matrix([[0,1],[-1,0]]),s.Matrix([[0,1],[-1,0]]))
G=s.diag(1,1,-1,-1); C=G*J
c=[]
for i in range(d):
    X=s.zeros(D)
    for n in range(D):
        if not ((n>>i)&1):
            X[n|(1<<i),n]=(-1)**((n&((1<<i)-1)).bit_count())
    c.append(X)
a=[x.T for x in c]
raw=[a[i]+sum((J[i,j]*c[j] for j in range(d)),Z) for i in range(d)]
mass=-sum((C[i,j]*raw[i]*raw[j]/2 for i,j in itertools.product(range(d),repeat=2)),Z)
emit=-sum((C[i,j]*(a[i]*a[j]+c[i]*c[j])/2 for i,j in itertools.product(range(d),repeat=2)),Z)-sum((G[i,i]*c[i]*a[i] for i in range(d)),Z)
assert mass==emit
def Qmat(Y,t):
    return sum((Y[i,j]*t[i]*t[j]/2 for i,j in itertools.product(range(len(t)),repeat=2)), Z)
def exp_nil(A):
    X=I; T=I
    for k in range(1,2*d+1):
        T=T*A/k; X+=T
        if T==Z: return X
    raise AssertionError('not nilpotent')
for ca,sa in [(s.Integer(1),s.Integer(0)),(s.Rational(3,5),s.Rational(4,5))]:
    U=s.BlockMatrix([[ca*s.eye(2),sa*s.eye(2)],[-sa*s.eye(2),ca*s.eye(2)]]).as_explicit()
    P=U*s.diag(0,0,1,1)*U.T
    assert U*J*U.T==J
    t=[sum((P[j,i]*a[j] for j in range(d)),Z) for i in range(d)]
    t += [sum(((s.eye(d)-P)[j,i]*c[j] for j in range(d)),Z) for i in range(d)]
    # real P here; false drawT=d(P^T e_i)=sum_j P[i,j] a_j, same by symmetry
    E=s.Matrix.hstack(s.eye(d),J)
    B=s.Matrix.hstack(J*P.T,s.eye(d)-P)
    BP=B*E.T
    assert BP.T==-BP
    # Obtain occupied ket from two columns via determinant.
    p=s.zeros(D,1)
    for i,j in itertools.combinations(range(d),2):
        p[(1<<i)|(1<<j),0]=s.Matrix([[U[i,2],U[i,3]],[U[j,2],U[j,3]]]).det()
    for i in range(d):
        Ki=raw[i]-sum((E[i,j]*t[j] for j in range(2*d)),Z)
        assert Ki*p==s.zeros(D,1)
        for j in range(2*d):
            assert Ki*t[j]+t[j]*Ki==B[i,j]*I
    for case in range(3):
        Y=s.zeros(2*d)
        for i in range(2*d):
            for j in range(i):
                Y[i,j]=s.Rational(((i+1)*(j+3)+case)%5-2,17)
                Y[j,i]=-Y[i,j]
        Q=Qmat(Y,t); psi=exp_nil(Q)*p
        M=E+B*Y
        dY=-M.T*C*M
        dg=(C*BP-C*B*Y*B.T).trace()/2
        assert mass*psi==(dg*I+Qmat(dY,t))*psi
print('exact original raw CAR mass decomposition + scalar/quadratic Riccati checks PASS (six cases)')
r=s.symbols('r',positive=True); m=s.symbols('m',real=True)
for n in (0,1):
    v=s.Matrix([1,r]) if n==0 else s.Matrix([r,1])
    LL=s.Matrix([[-1,-1],[1,1]])
    out=(s.eye(2)+(-1 if n==0 else 1)*m*LL)*v
    h=out[1]/out[0] if n==0 else out[0]/out[1]
    target=(r-m*(1+r))/(1+m*(1+r))
    assert s.simplify(h-target)==0
    assert s.simplify(h.subs(m,r/(1+r)))==0
    assert s.simplify(s.diff(h,m).subs(m,r/(1+r)))==-1
print('exact two occupied/free raw pair mass coordinates and slope PASS')
