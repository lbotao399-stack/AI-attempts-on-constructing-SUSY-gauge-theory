"""Independent finite verification for Poisson R124: exact two-mode Gaussian CAR
collision and nonnormal finite-energy polarization, with no inverse on the trace."""
import sympy as s
from itertools import product
from fractions import Fraction as F
I=s.I
m=s.Matrix([[0,1],[0,0]]); parity=s.diag(1,-1)
p=s.kronecker_product(m,s.eye(2));q=s.kronecker_product(parity,m)
Id=s.eye(4);Z=s.zeros(4);c=[p,q]
count=0
for rr,th in product((2,3,5),(1,-2)):
    # Exact real invertible two-mode Gaussian slice including a pairing shear.
    B=s.diag(1,rr,2,2*rr)
    L=Id+th*p*q
    C=L*B*L.T;ci=C.inv()
    for i,j,k,l in product(range(2),repeat=4):
        u,v,w,z=c[i],c[j].T,c[k],c[l].T
        # The coherent antisymmetric polynomial FG, not a naive CAR product.
        true=u*w*C + u*C*z - w*C*v + C*v*z
        bF=u+C*v*ci; aG=ci*w*C+z
        ctr=v*(ci*w*C)+(ci*w*C)*v
        assert ctr==ctr[0,0]*Id
        assert bF*C*aG == true+C*ctr
        count+=1
# Complex unrestricted profiles: H(P) may have either sign separately.
nrg=0; witness=False
for N in (3,4,7,10):
    l=(F(3),F(3),F(2),F(1)); pnorm=sum(x**N for x in l)
    w=[x**N/pnorm for x in l]
    for seed in range(3):
        # squared norms match a complex current with derived adjoint via transpose.
        M=[[((3*i+2*j+seed)%5-2)**2+((2*i-j+seed)%3-1)**2 for j in range(4)] for i in range(4)]
        D=lambda m:sum(w[i]*(1-l[j]/l[i])*m[i][j] for i,j in product(range(4),repeat=2))
        explicit=F(0)
        for i in range(4):
            for j in range(i+1,4):
                h=l[j]/l[i]
                explicit+=w[i]*(1-h)*(1-h**(N-1))*(M[i][j]+M[j][i])
        assert D(M)+D(list(zip(*M)))==explicit>=0
        nrg+=1
    M=[[0]*4 for _ in range(4)];M[3][0]=1
    assert D(M)<0
print(f'PASS {count} ordered two-mode Gaussian CAR contact checks; {nrg} nonnormal polarized spectral sums with degenerate ties, with a negative unsymmetrized example.')
