import sympy as S
import itertools
n=4;dim=1<<n
J2=S.Matrix([[0,1],[-1,0]]);J=S.diag(J2,J2)
Q=S.diag(1,1,0,0)
put=[];take=[]
for j in range(n):
    c=S.zeros(dim)
    for mask in range(dim):
        if not (mask>>j&1):
            c[mask|(1<<j),mask]=(-1)**((mask&((1<<j)-1)).bit_count())
    put.append(c);take.append(c.T)
L=[take[i]+sum((J[i,j]*put[j] for j in range(n)),S.zeros(dim)) for i in range(n)]
def word(xs):
    W=S.eye(dim)
    for i in xs: W=W*L[i]
    return W
vac=S.zeros(dim,1);vac[0]=1
bra=S.zeros(1,dim);bra[3]=1
count=0
for a,b in [(2,3),(S.Rational(1,3),5),(S.Rational(1,7),S.Rational(2,3))]:
    c=S.Rational(3,5);s=S.Rational(4,5)
    U=S.kronecker_product(S.Matrix([[c,-s],[s,c]]),S.eye(2))
    A=U*S.diag(a,a,b,b)*U.T
    assert A*J==J*A.T
    P=A*(S.eye(n)+A).inv()
    G=A*J
    C=sum((G[i,j]*put[i]*put[j] for i in range(n) for j in range(i+1,n)),S.zeros(dim))
    v=(S.eye(dim)+C+C*C/2)*vac
    D=Q*P+(S.eye(n)-Q)*(S.eye(n)-P)
    def read(xs): return (bra*word(xs)*v)[0]
    for k in range(5):
        for xs in itertools.product(range(n),repeat=k):
            last=S.Matrix([read(xs+(j,)) for j in range(n)])
            derivative=S.Matrix([sum(((-1)**(k-1-r)*read(xs[:r]+xs[r+1:]) for r in range(k) if xs[r]==j),S.Integer(0)) for j in range(n)])
            assert D*last==(S.eye(n)-2*Q)*J*derivative
            count+=1
print(count,'exact noncommuting thermal source SD word checks PASS')
