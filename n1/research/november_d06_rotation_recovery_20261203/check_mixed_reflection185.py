"""Exact spin seam, degenerate spectral, and two-gap checks for R185."""
from itertools import product
from random import Random
import sympy as s

def spin():
    I=s.I
    p=s.Matrix([[0,1],[1,0]]); q=s.Matrix([[0,-I],[I,0]])
    r=s.diag(1,-1)
    K=s.kronecker_product
    gamma=[K(r,s.eye(2)),K(p,p),K(p,q),K(p,r)]
    C=gamma[2]
    g5=gamma[0]*gamma[1]*gamma[2]*gamma[3]
    T=I*g5*gamma[0]
    P=I*g5*(gamma[1]-gamma[2])/s.sqrt(2)
    for S,targets in ((T,[-gamma[0],*gamma[1:]]),
                      (P,[gamma[0],gamma[2],gamma[1],gamma[3]])):
        assert s.simplify(S*S)==s.eye(4)
        assert s.simplify(S.T*C*S)==C
        assert s.simplify(S.det())==1
        for A,B in zip(gamma,targets):
            assert s.simplify(S*A*S)==B
    return 14

def spectral():
    rng=Random(185)
    checks=0
    for n in (4,6,9):
        for j in range(4):
            xs=[s.Rational(1+(i%3),4) for i in range(n)]
            A=s.zeros(n); B=s.zeros(n)
            for i in range(n):
                B[i,i]=rng.randrange(-3,4)
                for k in range(i+1,n):
                    A[i,k]=rng.randrange(-3,4); A[k,i]=-A[i,k]
                    B[i,k]=B[k,i]=rng.randrange(-3,4)
            ls=sorted(set(xs))
            tr={(l,h):sum(A[i,k]*B[k,i] for i,k in product(range(n),repeat=2)
                         if xs[i]==l and xs[k]==h) for l,h in product(ls,repeat=2)}
            for l,h in product(ls,repeat=2):
                assert tr[l,h]==-tr[h,l]
                if l==h:assert tr[l,h]==0
                checks+=1
            for L in (5,8,13):
                for a in range(L+1):
                    b=L-a
                    for c in (s.Rational(1,2),s.Rational(3,4),s.Rational(1)):
                        band=[(l,h) for l,h in product(ls,repeat=2) if min(l,h)>=c*max(l,h)]
                        f=lambda a,b:sum(l**b*h**a*tr[l,h] for l,h in band)
                        assert f(a,b)==-f(b,a)
                        gl=sum(l**L * ((h/l)**a-(h/l)**b)*tr[l,h]
                               for l,h in band if l>h)
                        assert gl==f(a,b)
                        checks+=2
    nodes=[s.Rational(k,6) for k in (1,2,4,5)]
    V=s.Matrix([[x**i for x in nodes] for i in range(4)])
    M=s.Matrix(4,4,lambda i,j:s.Rational(2*i-3*j,11))
    for a,b in product((1,2,4,7),repeat=2):
        A=V*s.diag(*(x**a for x in nodes))
        B=V*s.diag(*(x**b for x in nodes))
        D=A*M*B.T
        assert A.inv()*D*B.T.inv()==M
        checks+=1
    return checks

if __name__=="__main__":
    print(f"PASS: {spin()} exact spin-lift identities; {spectral()} exact finite mixed-block, symmetric-band and independent-gap moment assertions.")
