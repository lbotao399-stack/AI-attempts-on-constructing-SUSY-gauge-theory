"""Original October two-label restriction on a nonflat compact fiber."""
import mpmath as m
from fractions import Fraction as F
from math import factorial
from itertools import product
from all_tag_identity import pin_sources
from fixed_link_jet import jet

N,C,L,J,R=48,16,3,4,21
zero=(0,0,0,0)
e=(zero,1)
A=(F(3,5),F(4,5)) # in the scalar+i sigma_3 plane
V=(F(5,13),F(12,13))
I=(F(1),F(0))

def mul(a,b):return (a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0])
def inv(a):return (a[0],-a[1])
def apow(k):
    a=I
    for _ in range(abs(k)):a=mul(a,A if k>0 else inv(A))
    return a
def shift(x,d,s):
    y=list(x);y[d]=(y[d]+s)%N;return tuple(y)
def path(start,steps):
    out=I
    for d,s in steps:
        end=shift(start,d,s)
        positive=start if s==1 else end
        a=A if (positive,d)==e else I
        out=mul(out,a if s==1 else inv(a))
        start=end
    return out
def connector(x,axis,offset):
    # root-center axial route coordinate order (0,1,2,3)
    route=[(a,1 if k>=0 else -1) for a,k in enumerate(offset) for _ in range(abs(k))]
    end=shift(x,axis,L)
    shifted=tuple((a+b)%N for a,b in zip(x,offset))
    return mul(mul(path(x,route),path(shifted,[(axis,1)]*L)),inv(path(end,route)))
def form(a):return [str(a[0]),0,0,str(a[1])]
counts={i:sum(sum(x)==i for x in product((-1,0,1),repeat=J)) for i in range(-J,J+1)}
def pw(offset):
    out=F(1,3**(4*J))
    for j in offset:out*=counts[j]
    return out

def evaluate(axis,beta):
    pin_sources()
    if axis!='incoming_Rep.beta':raise ValueError('no Wilson bare beta substitution')
    beta=F(beta)
    O=(0,0,1,0)
    assert connector(zero,1,zero)==A and connector(zero,1,O)==I
    # All other coarse center connectors miss the unique changed fine bond.
    for y in product(range(C),repeat=4):
        x=tuple(L*k for k in y)
        if x[0] or x[2] or x[3]:continue # changed bond's transverse coordinates
        for d in range(4):
            assert connector(x,d,zero)==(A if (x,d)==e else I)
    # Both chosen predictor tags have known mass. Whenever another bond's
    # connectors are constant on support its selected value is the same,
    # regardless of whether its best branch is used.
    w0,w1=pw(zero),pw(O)
    minpair=min(1-apow(i)[0] for i in range(1,7))
    predictor_cut=minpair*F(1,3**(8*J))/2
    with m.workdps(60):
        def mpf_q(x): return m.mpf(x.numerator)/x.denominator
        v=form(V)
        k0,d0,_=jet(str(beta),2,v,form(A),digits=60)
        k1,d1,_=jet(str(beta),2,v,form(I),digits=60)
        g,_,_=jet(str(beta),2,form(I),form(I),digits=60)
        w0m,w1m=(w0,w1) if not beta else (mpf_q(w0),mpf_q(w1))
        # Suppress the common positive product only in the normalized
        # quotient. Also publish the raw product over unchanged bonds.
        Z=w0m*k0+w1m*k1
        z=w0m*d0+w1m*d1
        Num=w0m*k0 # observable: selected physical tag offset zero
        num=w0m*d0
        deriv=(num*Z-Num*z)/Z**2
        rest=g**(4*C**4-1)
        return dict(status='TWO_NATIVE_LABELS_RESTRICTED_NOT_CALENDAR_ADMITTED',
            labels=[list(zero),list(O)], bond_masses=list(map(str,(w0,w1))),
            shared_prior="product of native selected site masses and all unmarked selected bond masses",
            reduced_convention="divide both raw sums by shared_prior and product of unmarked kernels",
            frame_cut="1/4", axial_factor=16*(2*R+1)**4,
            predictor_cut=str(predictor_cut), common_log_other_kernel=str(m.log(rest)) if beta else '0',
            reduced_raw_Z=str(Z), reduced_raw_Z_beta=str(z),
            posterior_marked_derivative=str(deriv))
if __name__=='__main__':
    import json
    for b in ('0','1/17'):print(json.dumps(evaluate('incoming_Rep.beta',b),indent=2))
