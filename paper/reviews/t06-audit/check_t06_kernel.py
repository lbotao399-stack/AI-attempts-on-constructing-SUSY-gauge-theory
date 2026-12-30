from sympy import Rational, sqrt, simplify
from itertools import product

# fixed generator ordering: fine λ0..3, intermediate χ0..1, coarse ψ0..1,
# source tags η0..1. Each eliminated fermion sector has even dimension.
class E(dict):
    def __add__(a,b):
        if not isinstance(b,E): b=E({0:b})
        c=E(a)
        for k,v in b.items(): c[k]=simplify(c.get(k,0)+v)
        return E({k:v for k,v in c.items() if v!=0})
    __radd__=__add__
    def __neg__(a):return E({k:-v for k,v in a.items()})
    def __sub__(a,b):return a+-b
    def __mul__(a,b):
        if not isinstance(b,E): return E({k:simplify(v*b) for k,v in a.items() if simplify(v*b)!=0})
        c=E()
        for p,x in a.items():
            for q,y in b.items():
                if p&q:continue
                n=sum((q&((1<<i)-1)).bit_count() for i in range(10) if (p>>i)&1)
                k=p|q;c[k]=simplify(c.get(k,0)+(-1)**n*x*y)
        return E({k:v for k,v in c.items() if v!=0})
    __rmul__=__mul__
    def integ(a,inds):
        I=sum(1<<i for i in inds)
        # Move integrated generators to the right, preserve their internal order.
        out=E()
        for p,v in a.items():
            if p&I!=I: continue
            q=p^I;n=sum((q&((1<<i)-1)).bit_count() for i in [] )
            n=sum((q>> (i+1)).bit_count() for i in inds)
            out[q]=simplify((-1)**n*v)
        return E({k:v for k,v in out.items() if v!=0})

def g(i):return E({1<<i:1})
one=E({0:1})
l=[g(i) for i in range(4)]; x=[g(i) for i in (4,5)]; y=[g(i) for i in (6,7)]
t=1/sqrt(3);c=Rational(4,9)
# Q = (I I)/sqrt(2), QQ^T=I and Q(C^-1⊕C^-1)Q^T=C^-1.
ql=[(l[0]+l[2])*(1/sqrt(2)),(l[1]+l[3])*(1/sqrt(2))]
z=[x[i]-ql[i]*t for i in range(2)]
w=[y[i]-x[i]*t for i in range(2)]
v=[y[i]-ql[i]/3 if False else y[i]-ql[i]*Rational(1,3) for i in range(2)]
K1=one*Rational(1,3)+z[0]*z[1]
K2=one*Rational(1,3)+w[0]*w[1]
Kd=one*c+v[0]*v[1]
assert K1.integ([4,5])==one
assert K2.integ([6,7])==one
assert (K2*K1).integ([4,5])==Kd
# Every fine exterior monomial, both ordinary and odd source tags.
count=0
for mask in range(16):
 for tag in range(4):
    f=one
    for i in range(4):
        if mask>>i&1:f=f*l[i]
    for i in range(2):
        if tag>>i&1:f=f*g(8+i)
    lhs=(K2*(K1*f).integ(range(4))).integ([4,5]);rhs=(Kd*f).integ(range(4))
    assert lhs==rhs,(mask,tag,lhs,rhs)
    count+=1
# Source-bearing polynomial witness: a middle variable cannot be silently discarded.
assert (K2*z[0]*K1).integ([4,5]) != E()
# Cross covariance of centered χ and ψ (conditional fine field fixed) from original kernel.
for i,j in product(range(2),repeat=2):
 got=(K2*(z[i]*v[j])*K1).integ([4,5]).integ([6,7])
 target=E({0:simplify(t/3*(1 if (i,j)==(0,1) else -1 if (i,j)==(1,0) else 0))}) if i!=j else E()
 assert got==target,(i,j,got,target)
print(f'PASS normalized plus-sign kernels, composition, {count} source/parity basis checks, middle-source nonzero, 4 cross covariances')
