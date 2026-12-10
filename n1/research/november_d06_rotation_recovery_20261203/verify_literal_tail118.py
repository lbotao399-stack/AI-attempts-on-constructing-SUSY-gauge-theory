"""Exact finite compatibility, coherent recovery and reflected hard-arc checks.
This does not implement the original analytic transfer or the path-tail proof."""
import itertools
from fractions import Fraction as F
import sympy as S
I=S.I
e=S.Matrix([[0,1],[-1,0]])
E=-e
Id=S.eye(2); Z=S.zeros(2)
sigma=[S.Matrix([[0,1],[1,0]]), S.Matrix([[0,-I],[I,0]]), S.diag(1,-1)]
def block(a,b,c,d):return a.row_join(b).col_join(c.row_join(d))
g=[block(Z,I*s,-I*s,Z) for s in sigma]
gt=block(Id,Z,Z,-Id)
g5=g[0]*g[1]*g[2]*gt
ch=block(Z,e,e,Z)
L=ch.inv()*g5
assert L==S.diag(E,E)
assert g5==block(Z,Id,Id,Z)
assert all(E.T*S.conjugate(I*e*s)*E==I*e*s for s in sigma)
assert L.T*ch==ch*g5*ch
ncheck=0
for nt in (1,2):
    C=S.diag(*([ch]*nt)); G=S.diag(*([g5]*nt)); LL=C.inv()*G
    n=4*nt
    for k in range(1,7):
        J0=S.Matrix(n,n,lambda i,j: S.Rational((7*i+3*j+5*k)%13-6,19)+I*S.Rational((2*i+11*j+3*k)%17-8,23))
        J=C.inv()*(J0-J0.T)
        nat=G*J.conjugate().T*G
        assert J.T*C==C*J and nat.T*C==C*nat
        assert LL.T*C*J.conjugate()*LL==C*nat
        assert G*nat.conjugate().T*G==J
        avg=(J+nat)/2
        assert avg.T*C==C*avg and G*avg.conjugate().T*G==avg
        ncheck+=5

def car(n):
    ans=[]
    for i in range(n):
        a=S.zeros(1<<n)
        for k in range(1<<n):
            if (k>>i)&1:
                s=(-1)**((k&((1<<i)-1)).bit_count())
                a[k^(1<<i),k]=s
        ans.append(a)
    return ans
def exterior(M):
    n=M.rows
    ans=S.zeros(1<<n)
    for i in range(1<<n):
        ri=[j for j in range(n) if (i>>j)&1]
        for k in range(1<<n):
            rk=[j for j in range(n) if (k>>j)&1]
            if len(ri)==len(rk):
                ans[i,k]=M.extract(ri,rk).det() if ri else 1
    return ans
def comb(row,arr):
    return sum((row[j]*arr[j] for j in range(len(arr))),S.zeros(arr[0].rows))
def eq(a,b):return all(S.expand(x)==0 for x in (a-b))
c=car(4); cd=[x.T for x in c]
rot=exterior(S.diag(E.T,E.T))
B=S.kronecker_product(S.Matrix([[S.Rational(3,4),S.Rational(1,11)],[S.Rational(1,11),S.Rational(4,5)]]),Id)
r=S.Rational(1,4)
fcheck=0
for k in range(1,5):
    coeff=sum((I*e*s*S.Rational(k+i,20+2*i) for i,s in enumerate(sigma)),S.zeros(2))
    A=S.kronecker_product(S.Matrix([[0,1],[-1,0]]),coeff)
    assert A.T==-A
    N=-sum((A[i,j]*c[i]*c[j] for i in range(4) for j in range(4)),S.zeros(16))/(2*r)
    Lp=S.eye(16)+N+N*N/2
    C=(Lp*exterior(r*B.inv())*Lp.conjugate().T).applyfunc(S.expand) # omit scalar determinant, harmless here
    assert eq(rot*C.conjugate()*rot.T,C)
    for i in range(4):
        assert eq(rot*c[i].conjugate()*rot.T,comb(S.diag(E,E).row(i),c))
        assert eq(rot*cd[i].conjugate()*rot.T,comb(S.diag(E,E).row(i),cd))
        # Verify the exact B pull sign and orientation on all Fock states.
        assert eq(comb(B.row(i),c)*C,r*C*c[i]-C*comb(A.conjugate().T.row(i),cd))
        assert eq(C*comb(B.row(i),cd),r*cd[i]*C+comb(A.row(i),c)*C)
        fcheck+=4
    for j in range(3):
        alpha=S.Matrix([[S.Rational((j+2*i+1)%5-2,7)+I*S.Rational((i+2*j)%3-1,11) for i in range(4)]])
        delta=S.Matrix([[S.Rational((i+j+2)%7-3,9)-I*S.Rational((3*i+j)%5-2,13) for i in range(4)]])
        raw=comb(alpha,c)+comb(delta,cd)
        u=alpha*B/r; v=delta+alpha*A.conjugate().T/r
        assert eq(comb(u,c)*C+C*comb(v,cd),C*raw)
        u=alpha-delta*A/r; v=delta*B/r
        assert eq(comb(u,c)*C+C*comb(v,cd),raw*C)
        fcheck+=2

# Exact hard geometric cancellations on roots of unity using rational i or -1.
arc=0
for N in (8,12,16,20,24):
    for w in (-1,S.I,-S.I):
        assert w**N==1 and w!=1
        for q in (S.Rational(1,4),S.Rational(2,3),S.Rational(9,10),S.Integer(1)):
            for t0 in (1,2,3):
                if 2*t0>N:continue
                x=q*w
                z=S.expand(sum(x**t for t in range(t0,N-t0+1)))
                assert S.expand((1-x)*z-x**t0*(1-x**(N-2*t0+1)))==0
                assert S.expand(4*q**(2*t0)-z*S.conjugate(z)*(1-x)*(1-S.conjugate(x)))>=0
                arc+=2

# Positive-law Fourier Gram and exact partial Parseval on a finite 2D periodic grid.
# Four equiprobable translation seeds, real fields, no physical Wilson inference.
fourier=0
N=4
fields=[[[F(((3*t+5*x+2*s)*(t+1)+s*x)%17-8,11) for x in range(N)] for t in range(N)] for s in range(3)]
weights=[F(1,3)]*3
for u in range(N):
    Zmu=F(0)
    for p in range(N):
        vals=[S.expand(sum((S.I)**(u*t+p*x)*S.Rational(f[t][x].numerator,f[t][x].denominator) for t in range(N) for x in range(N))) for f in fields]
        mu=sum(v/S.Integer(3) for v in vals)
        var=S.expand(sum((v-mu)*S.conjugate(v-mu)/S.Integer(3) for v in vals))
        assert var>=0
        Zmu+=var
        fourier+=1
    # Spatial orthogonality against independent time Fourier vectors.
    rhs=S.Integer(0)
    for x in range(N):
        vals=[sum(S.I**(u*t)*S.Rational(f[t][x].numerator,f[t][x].denominator) for t in range(N)) for f in fields]
        mu=sum(v/S.Integer(3) for v in vals)
        rhs+=sum((v-mu)*S.conjugate(v-mu)/S.Integer(3) for v in vals)
    assert S.expand(Zmu/N-rhs)==0
    fourier+=1
print(f"exact: {ncheck} compatible/involution matrix checks; {fcheck} actual spin-Gaussian CAR/recovery checks; {arc} finite hard geometric arc checks; {fourier} positive Gram/Parseval checks")

