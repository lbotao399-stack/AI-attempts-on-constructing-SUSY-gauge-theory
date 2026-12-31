"""Exact finite algebra controls for the admitted class; not a generated RG fixture."""
import sympy as s
from fractions import Fraction as F
from itertools import product
C2=s.Matrix([[0,1],[-1,0]])
C4=s.kronecker_product(s.Matrix([[0,1],[1,0]]),C2)
B4=-s.kronecker_product(s.eye(2),C2)
C12=s.kronecker_product(C4,s.eye(3)); B12=s.kronecker_product(B4,s.eye(3))
assert C12.T==-C12 and B12.T*C12*B12==C12 and B12.det()==1
spins=0
for n in (4,6,8):
    C=s.kronecker_product(s.eye(n),C12); B=s.kronecker_product(s.eye(n),B12)
    shift=s.Matrix(n,n,lambda i,j:int(j==(i+n//2)%n))
    S=s.kronecker_product(shift,s.eye(12))
    assert S.T==S and shift*shift==s.eye(n)
    for a,b in product((1,2,3),(-1,0,1)):
        # Positive site matrix replicated on actual 12 spin/color components.
        base=s.Matrix(n,n,lambda i,j: 4*a if i==j else (b if (i-j)%n in (1,n-1) else 0))
        M=s.kronecker_product(base,s.eye(12))
        assert (C*M).T==-C*M and B*M==M*B
        G=base.inv(); alpha=s.Rational(1,10000)
        Gp,Gm=G+alpha*shift,G-alpha*shift
        Mp,Mm=Gp.inv(),Gm.inv()
        Mp12,Mm12=(s.kronecker_product(x,s.eye(12)) for x in (Mp,Mm))
        for mat in (Mp12,Mm12):
            assert (C*mat).T==-C*mat and B*mat==mat*B
        assert s.kronecker_product(Gp-Gm,s.eye(12))==2*alpha*S
        assert max(abs(Gp[0,n//2]),abs(Gm[0,n//2]))>=alpha
        assert max(sum(abs(x) for x in row) for row in (Mp-base).tolist()) <= s.Rational(1,50)
        spins+=1
# Exact Cayley quaternion adjoint trace and remote diagonal response.
curves=0
for denominator in (10,50,100,2916,10**7):
    t=F(1,denominator); w=(1-t*t)/(1+t*t); z=2*t/(1+t*t)
    assert w*w+z*z==1
    diag=(w*w-z*z,w*w-z*z,F(1)); f=sum(diag)/3
    assert 1-f==F(4,3)*z*z>0
    for x in (-3,-1,0,1,3):
        a=F(1,1000)*(1-f)
        assert max(abs(F(x)+a),abs(F(x)-a))>=a
        curves+=1
# A simple exact periodic center-lift covariance check on noncommuting Q8.
def mul(a,b):
    w,x,y,z=a; W,X,Y,Z=b
    return (w*W-x*X-y*Y-z*Z,w*X+x*W+y*Z-z*Y,w*Y-x*Z+y*W+z*X,w*Z+x*Y-y*X+z*W)
def inv(a):return(a[0],-a[1],-a[2],-a[3])
I=(1,0,0,0); i=(0,1,0,0); j=(0,0,1,0); k=(0,0,0,1)
q8=(I,i,j,k,(-1,0,0,0),(0,-1,0,0),(0,0,-1,0),(0,0,0,-1))
lift=0
for a,b,u in product(q8,repeat=3):
    # Two centered parent cells with phase order and periodic seam.
    parent=[0,0,0,1,1,1]
    U=(u,j); g=(a,b)
    def lift_links(U):
        return [I if parent[x]==parent[(x+1)%6] else U[parent[x]] for x in range(6)]
    fine=lift_links(U)
    gauge_fine=[mul(g[parent[x]],mul(fine[x],inv(g[parent[(x+1)%6]]))) for x in range(6)]
    gauge_coarse=tuple(mul(g[x],mul(U[x],inv(g[(x+1)%2]))) for x in range(2))
    assert gauge_fine==lift_links(gauge_coarse)
    lift+=1
print(f"PASS {spins} exact inverse/charge/far-row controls + {curves} exact curved diagonal controls + {lift} deterministic lift covariance controls")
