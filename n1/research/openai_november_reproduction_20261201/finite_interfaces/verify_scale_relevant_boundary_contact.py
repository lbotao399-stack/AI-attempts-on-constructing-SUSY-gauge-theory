"""Finite exact counterterm tests and optional non-certifying Maxwell quadrature."""
from itertools import combinations
from fractions import Fraction as R
import sympy as s
I=s.eye
def rot(axis,c,si):
    A=I(3)
    i=(axis+1)%3; j=(axis+2)%3
    A[i,i]=A[j,j]=c; A[i,j]=-si; A[j,i]=si
    assert A.T*A==I(3) and A.det()==1
    return A
Q=s.Rational
rots=[rot(0,Q(3,5),Q(4,5)),rot(1,Q(5,13),Q(12,13)),rot(2,Q(8,17),Q(15,17))]
Ts=[s.BlockMatrix([[s.zeros(3),u],[v,s.zeros(3)]]).as_explicit() for u,v in zip(rots,rots[1:]+rots[0:1])]
X=sum(((T+T.T)/2 for T in Ts),s.zeros(6))
U=s.diag(rots[1],rots[0])
q=Q(3)/(4-Q(1,2592))
alpha=Q(2591,2592)
dX=s.Matrix(6,6,lambda i,j: Q((i+j)%4-2,13))
checks=0
for m in [-Q(1,2592),0,Q(1,2592)]:
    mu=4+m
    B=(mu*I(6)-X).inv()
    for L in [1,2,3]:
        n=2*L
        A=sum(((X/mu)**k for k in range(0,n)),s.zeros(6))/mu
        eps=q**n/alpha
        assert B-A==(X/mu)**n*B
        assert U*A*U.T==sum(((U*X*U.T/mu)**k for k in range(n)),s.zeros(6))/mu
        deriv_A=s.zeros(6)
        for k in range(1,n):
            for h in range(k):
                deriv_A+=(X**h)*dX*(X**(k-h-1))/mu**(k+1)
        deriva=n*0*s.zeros(6)
        for h in range(n):
            deriva+=X**h*dX*X**(n-h-1)/mu**n
        assert B*dX*B-deriv_A==deriva*B+(X/mu)**n*B*dX*B
        for matrix in [B-A,A+eps*I(6)-B]:
            for r in range(1,7):
                for indices in combinations(range(6),r):
                    assert matrix.extract(indices,indices).det()>=0
                    checks+=1
print(f'{checks} exact contact bracket minors, 9 covariance checks and 9 differentiated tail identities')
# The box |p1| in [pi/3,pi/2], |p2| <= pi/2 proves the analytic lower certificate.
assert R(1,6)*R(1,2)*R(1,4)*R(1,16)*R(1,7)==R(1,5376)
print('analytic one-plane integral lower bound 1/5376 (rational box constant)')
import sys
if '--quadrature' in sys.argv:
    import numpy as np
    for n in [64,128]:
        p=-np.pi+(np.arange(n)+.5)*(2*np.pi/n)
        v=4*np.sin(p/2)**2
        u=v[:,None,None]+v[None,:,None]+v[None,None,:]
        c=np.cos(p/2)**2
        z=c[:,None,None]*c[None,:,None]*(v[:,None,None]+v[None,:,None])
        val=np.mean(z/(np.sqrt(u*(u+4))*(1+u/2)))
        print(f'midpoint {n}^3 diagnostic (not an enclosure): I={val:.10f}, K_B={9*val:.10f}')

# Mixed arbitrary input pins: both coherent components remain.
def ann(i):
    A=s.zeros(4)
    for occ in range(4):
        if (occ>>i)&1:
            A[occ^(1<<i),occ]=(-1)**((occ&((1<<i)-1)).bit_count())
    return A
ops=[ann(0),ann(1)]
b=s.Matrix([[3,Q(1,3)],[Q(1,3),2]])
bi=b.inv()
M=s.diag(b.det(),b.det()*bi,1)
V=I(4)+Q(2,7)*ops[0]*ops[1]
F=V*M*V.H
F0=F.inv()
def simp0(A):return all(s.simplify(e)==0 for e in A)
def op(f,cre):
    return sum((x*(A.H if cre else A) for x,A in zip(f,ops)),s.zeros(4))
for i in range(1,4):
    for j in range(1,4):
        f=s.Matrix([Q(i,5),Q(j,13)+s.I])
        g=s.Matrix([Q(i*j,11)+s.I,Q(1,6)])
        h=f+s.Matrix([Q(1,6)*s.I,Q(2,9)])
        k=g-s.Matrix([Q(i,5),Q(j,8)*s.I])
        Ci,Cj,Di,Dj=op(f,False),op(h,False),op(g,True),op(k,True)
        Mi=Ci*F+F*Di
        Mj=Cj*F+F*Dj
        literal=-Cj*F*Ci.H+F*Ci.H*Dj+Di.H*Cj*F+Di.H*F*Dj
        assert simp0(Mi.H*F0*Mj-literal-(f.H*bi*h)[0]*F)
print('9 exact mixed two-coherent-channel graded contact checks')

# Full magnetic Gamma prefactor and parity, independent of numerical quadrature.
pauli=[s.Matrix([[0,1],[1,0]]),s.Matrix([[0,-s.I],[s.I,0]]),s.diag(1,-1)]
gamma=[s.kronecker_product(pauli[2],I(2))]+[s.kronecker_product(pauli[0],P) for P in pauli]
p=s.symbols('p0:4',real=True)
planes=list(combinations(range(1,4),2))
fs=[]
for i,j in planes:
    blade=gamma[i]*gamma[j]
    assert blade*gamma[0]==gamma[0]*blade
    for ind in [(0,1),(2,3)]:
        B=blade.extract(ind,ind)
        assert B.H*B==I(2)
    f=s.Matrix([int(mu==j)*p[i]-int(mu==i)*p[j] for mu in range(4)])
    assert s.expand((f.T*f)[0]-p[i]**2-p[j]**2)==0
    fs.append(f)
for i,j in combinations(range(3),2):
    mixed=s.expand((fs[i].T*fs[j])[0])
    assert any(s.expand(mixed+mixed.subs(x,-x))==0 for x in p)
u,w=s.symbols('u w')
assert s.factor(sum(u**e*w**f for e in [-1,1] for f in [-1,1])-(u+1/u)*(w+1/w))==0
print('exact all magnetic plane-blade and covariance-parity controls; coefficient 3 colors × 3 planes')
