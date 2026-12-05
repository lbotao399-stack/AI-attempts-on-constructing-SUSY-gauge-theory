"""Exact rational checks of lifted/unsaturated Pfaffian bounds on skew accretive fixtures."""
import itertools
import random
import sympy as s
seed=random.Random(4701)
J2=s.Matrix([[0,1],[-1,0]])
n=8
C=s.diag(*([J2]*(n//2)))
CB=C[:4,:4]
CE=C[4:,4:]
count=0
def pf(m):
    if not m.rows: return s.Integer(1)
    return s.Add(*[(1 if j%2 else -1)*m[0,j]*pf(m.extract([i for i in range(1,m.rows) if i!=j],
                [i for i in range(1,m.rows) if i!=j])) for j in range(1,m.rows)])
def pd(a):
    return all(a[:k,:k].det()>0 for k in range(1,a.rows+1))
for ii in range(36):
    r=1+ii%2
    m=s.Rational(1,2+ii%5); dl=s.Rational(1+ii%4,7)
    X=s.Matrix(3,n,[s.Rational(seed.randrange(-3,4),7) for _ in range(3*n)])
    L=s.Matrix(n,n,[s.Rational(seed.randrange(-4,5),11) for _ in range(n*n)])
    D0=X.T*X+L-L.T
    D=m*s.eye(n)+(D0+C.inv()*D0.T*C)/2
    A=C*D
    assert A.T==-A;count+=1
    DD=D[4:,4:];S=D[:4,:4]-D[:4,4:]*DD.inv()*D[4:,:4]
    assert pd((S+S.T)/2-m*s.eye(4)) or all(x>=0 for x in ((S+S.T)/2-m*s.eye(4)).eigenvals());count+=1
    J=s.Matrix(2*r,4,[s.Rational(seed.randrange(-3,4),5) for _ in range(8*r)])
    p=pf(A);P=s.diag(s.eye(4),s.zeros(4));q=pf(C*(D+dl*P))
    M=J*S.inv()*CB.inv()*J.T
    assert p>0 and q>=p;count+=1
    assert pf(CB*S)*pf(CE*DD)==p;count+=1
    assert pf(CB*(S+dl*s.eye(4)))*pf(CE*DD)==q;count+=1
    assert (p*pf(M))**2 * dl**(2*r) <= (J*J.T).det()*q*q;count+=1
    assert q/p <= (1+dl/m)**2;count+=1
    gram_delta=(S+dl*s.eye(4)).T*(S+dl*s.eye(4))-S.T*S-dl**2*s.eye(4)
    assert gram_delta==dl*(S+S.T) and pd(gram_delta);count+=1
D=s.diag(0,0,1,1);P=s.diag(1,1,0,0);CS=s.diag(J2,J2)
for d in (s.Rational(1,13),s.Rational(2,7),s.Integer(2)):
    assert pf(CS*(D+d*P))/d==1;count+=1
print(count,'exact rational accretive-Schur, paired-source and vacuum comparisons')
