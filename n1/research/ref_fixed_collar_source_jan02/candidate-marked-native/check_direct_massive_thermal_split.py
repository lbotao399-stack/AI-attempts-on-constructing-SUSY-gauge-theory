import sympy as S
import itertools
n=4;dim=1<<n
J2=S.Matrix([[0,1],[-1,0]]);J=S.diag(J2,J2)
Q=S.diag(1,1,0,0);Gamma=2*Q-S.eye(n);C=J*Gamma
put=[];take=[]
for j in range(n):
    c=S.zeros(dim)
    for mask in range(dim):
        if not (mask>>j&1):
            c[mask|(1<<j),mask]=(-1)**((mask&((1<<j)-1)).bit_count())
    put.append(c);take.append(c.T)
L=[take[i]+sum((J[i,j]*put[j] for j in range(n)),S.zeros(dim)) for i in range(n)]
M=-sum((C[i,j]*L[i]*L[j] for i in range(n) for j in range(i+1,n)),S.zeros(dim))
assert M**3==S.zeros(dim)
for i in range(n):
    assert L[i]*M==M*L[i]
    assert take[i]*M-M*take[i]==-sum((Gamma[i,j]*L[j] for j in range(n)),S.zeros(dim))
vac=S.zeros(dim,1);vac[0]=1
def pair(B):
    K=sum((B[i,j]*put[i]*put[j] for i in range(n) for j in range(i+1,n)),S.zeros(dim))
    return (S.eye(dim)+K+K*K/2)*vac
pairJ=pair(J)
assert M.T*pairJ==S.zeros(dim,1)
bra=S.zeros(1,dim);bra[3]=1
count=0;sd=0
for a,b in [(2,3),(S.Rational(1,3),5),(S.Rational(1,7),S.Rational(2,3))]:
    c=S.Rational(3,5);s=S.Rational(4,5)
    U=S.kronecker_product(S.Matrix([[c,-s],[s,c]]),S.eye(2))
    A=U*S.diag(a,a,b,b)*U.T
    v=pair(A*J);P=A*(S.eye(n)+A).inv()
    for m in [S.Rational(-2,3),S.Rational(-1,2),S.Integer(0),S.Rational(1,3),S.Rational(2,3),S.Integer(1)]:
        vm=(S.eye(dim)+m*M+m*m/2*M*M)*v;Pm=P-m*Gamma
        for i in range(n):
            assert take[i]*vm==sum((Pm[i,j]*L[j]*vm for j in range(n)),S.zeros(dim,1))
            count+=1
        assert (pairJ.T*vm)[0]==(pairJ.T*v)[0]
        D=Q*Pm+(S.eye(n)-Q)*(S.eye(n)-Pm)
        assert D==Q*P+(S.eye(n)-Q)*(S.eye(n)-P)-m*S.eye(n)
        # all SD words through 2, including repeated slots
        def read(xs):
            W=S.eye(dim)
            for i in xs: W=W*L[i]
            return (bra*W*vm)[0]
        for k in range(3):
            for xs in itertools.product(range(n),repeat=k):
                last=S.Matrix([read(xs+(j,)) for j in range(n)])
                derivative=S.Matrix([sum(((-1)**(k-1-r)*read(xs[:r]+xs[r+1:]) for r in range(k) if xs[r]==j),S.Integer(0)) for j in range(n)])
                assert D*last==(S.eye(n)-2*Q)*J*derivative
                sd+=1
print(count,'exact massive split slot checks;',sd,'massive ordered SD checks; top pressure invariant PASS')
