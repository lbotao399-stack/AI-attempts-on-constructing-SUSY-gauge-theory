import json
from math import comb
from fractions import Fraction as F

def binlow(k,j,x):
    # Exact rational standard binomial CDF.
    return sum((comb(k,i)*x**i*(1-x)**(k-i) for i in range(j+1)),F())

def operator_poly_scalar(k,j,x):
    v=F(1); h=F(1)
    for i in range(1,j+1):
        v=x*v
        h=(1-x)*h+comb(k,i)*v
    for _ in range(k-j):
        h*=1-x
    return h

def smallest(tol):
    for k in range(2,400,2):
        j=k//2
        p=binlow(k,j,F(1,4)); q=binlow(k,j,F(3,4))
        assert p>=F(1,2)
        assert operator_poly_scalar(k,j,F(3,4))==q
        if q/p<tol:
            return dict(k=k,j=j,scale_display=float(1/p),above3over4_display=float(q/p),max_worst_actions=k+j)
    raise AssertionError

# Rigorous negative control for identifiability from same-length KMS samples.
# Paired eigenvalues x=1,y=1/2, source A = T B T with B offdiag unit norm.
# Move both levels by c=1/4 and duplicate exactly c^-36 times, adding common spectator 1
# to both ensembles. This exactly preserves all quartets U and Z while crossing cutoff.
def Uraw(x,y,k): return (x**(34-k)*y**(k-2)+y**(34-k)*x**(k-2))*(x*y)**2
x,y,c=F(1),F(1,2),F(1,4)
multiplicity=4**36
z0=1+x**36+y**36
z1=1+multiplicity*((c*x)**36+(c*y)**36)
assert z0==z1 and c*x<F(2,5)<y
u={k:Uraw(x,y,k)/z0 for k in (10,12,14)}
assert all(u[k]==multiplicity*Uraw(c*x,c*y,k)/z1 for k in u)
curv=(u[10]+u[14])/2-u[12]
assert curv>0
print(json.dumps(dict(filters={str(p):smallest(F(1,10**p)) for p in (7,8,16,17)},
 negative_control=dict(identical_Z=True, identical_positive_words=True, identical_source_relative_norm=True, 
                       positive_curvature_exact=str(curv),tail_fraction_high=0,tail_fraction_low=1,
                       cutoff="2/5", compressed_copy_count=str(multiplicity))),indent=2))
