#!/usr/bin/env python3
"""Separate exact spinor and full-period algebra for certify_original_ward.

No floating-point arithmetic. At period twelve all spatial cosines belong
to Q(sqrt(3)); after the complete orbit sum every displayed coefficient
and its original mass derivative is rational. Temporal kernels are
evaluated by finite Chebyshev polynomials, independently of the interval
checker's square roots and geometric images.
"""
from collections import Counter
from fractions import Fraction
from itertools import combinations, combinations_with_replacement
from pathlib import Path
import hashlib
import json

from certify_original_ward import UNIT, matrix, multiplicity


class Quadratic:
    __slots__ = ('a', 'b')

    def __init__(self, a=0, b=0):
        self.a, self.b = Fraction(a), Fraction(b)

    def __add__(self, x):
        if isinstance(x, Derivative):
            return NotImplemented
        x=quadratic(x)
        return Quadratic(self.a+x.a,self.b+x.b)

    __radd__=__add__

    def __neg__(self):
        return Quadratic(-self.a,-self.b)

    def __sub__(self, x):
        if isinstance(x, Derivative):
            return NotImplemented
        return self+-quadratic(x)

    def __rsub__(self, x):
        return quadratic(x)+-self

    def __mul__(self, x):
        if isinstance(x, Derivative):
            return NotImplemented
        x=quadratic(x)
        return Quadratic(self.a*x.a+3*self.b*x.b,self.a*x.b+self.b*x.a)

    __rmul__=__mul__

    def __truediv__(self, x):
        if isinstance(x, Derivative):
            return NotImplemented
        x=quadratic(x)
        den=x.a*x.a-3*x.b*x.b
        assert den
        return self*Quadratic(x.a/den,-x.b/den)

    def __rtruediv__(self,x):
        return quadratic(x)/self

    def __eq__(self,x):
        x=quadratic(x)
        return self.a==x.a and self.b==x.b


def quadratic(x):
    return x if isinstance(x,Quadratic) else Quadratic(x)


class Derivative:
    __slots__=('v','d')

    def __init__(self,value=0,derivative=0):
        self.v,self.d=quadratic(value),quadratic(derivative)

    def __add__(self,x):
        x=derivative(x)
        return Derivative(self.v+x.v,self.d+x.d)

    __radd__=__add__

    def __neg__(self):
        return Derivative(-self.v,-self.d)

    def __sub__(self,x):
        return self+-derivative(x)

    def __rsub__(self,x):
        return derivative(x)+-self

    def __mul__(self,x):
        x=derivative(x)
        return Derivative(self.v*x.v,self.d*x.v+self.v*x.d)

    __rmul__=__mul__

    def __truediv__(self,x):
        x=derivative(x)
        return Derivative(self.v/x.v,(self.d-self.v*x.d/x.v)/x.v)

    def __rtruediv__(self,x):
        return derivative(x)/self

    def __eq__(self,x):
        x=derivative(x)
        return self.v==x.v and self.d==x.d


def derivative(x):
    return x if isinstance(x,Derivative) else Derivative(x)


def chebyshev_t(x,j):
    assert j>=0
    a,b=derivative(1),derivative(x)
    if j==0:
        return a
    for _ in range(1,j):
        a,b=b,2*x*b-a
    return b


def chebyshev_u(x,j):
    if j==-1:
        return derivative(0)
    assert j>=0
    a,b=derivative(1),derivative(2*x)
    if j==0:
        return a
    for _ in range(1,j):
        a,b=b,2*x*b-a
    return b


def fermion_time(n,u,ss,t):
    cf=(u*u+1+ss)/(2*u)
    f=chebyshev_u(cf,n//2-t-1)/(2*u*chebyshev_t(cf,n//2))
    df=-chebyshev_t(cf,n//2-t)/(2*u*chebyshev_t(cf,n//2))
    return f,df,u-cf


def gauge_time(n,cg,t):
    g=chebyshev_t(cg,n//2-t)/(2*(cg*cg-1)*chebyshev_u(cg,n//2-1))
    dg=-chebyshev_u(cg,n//2-t-1)/(2*chebyshev_u(cg,n//2-1))
    return g,dg


def undifferenced(n,m,aa,t):
    w=sum(aa,Quadratic())
    ss=sum((a*(2-a) for a in aa),Quadratic())
    u=1+m+w
    f,df,d=fermion_time(n,u,ss,t)
    if w==0:
        # Full time sum of each electric clover row:
        # cosine polynomial at separated time - its missing zero frequency
        # + the true toron value 1/(3N), summed over three electric planes.
        mag=derivative(Fraction(1,n))
        ele=derivative(-Fraction(2,n))
        cross=derivative(0)
    else:
        cg=1+w
        gg,dg=gauge_time(n,cg,t)
        magnetic=sum((2*(aa[i]+aa[j])*(1-aa[i]/2)*(1-aa[j]/2)
                      for i,j in combinations(range(3),2)),Quadratic())
        # This form evaluates the complete electric Laurent numerator by
        # actual time shifts, without replacing it by its pole value.
        gp,_=gauge_time(n,cg,t+1)
        gm,_=gauge_time(n,cg,t-1)
        gpp,_=gauge_time(n,cg,t+2)
        gmm,_=gauge_time(n,cg,t-2)
        ele=(3-w/2)*(gg-(gpp+gmm)/2)/2+ss*(gg+(gp+gm)/2)/2
        mag=magnetic*gg
        cross=magnetic*dg
    return [[-(mag+ele)*df, ele*df-cross*f, (mag+ele)*d*f],
            [(mag-ele)*d*f, ele*d*f, -(mag-ele)*df-2*cross*f]]


def exact_period_twelve(mass):
    n,t=12,4
    cosines=[Quadratic(1),Quadratic(0,Fraction(1,2)),Quadratic(Fraction(1,2)),
             Quadratic(),Quadratic(-Fraction(1,2)),Quadratic(0,-Fraction(1,2)),Quadratic(-1)]
    total=[[Derivative() for _ in range(3)] for _ in range(2)]
    count=0
    for coords in combinations_with_replacement(range(7),3):
        aa=[1-cosines[j] for j in coords]
        mult=multiplicity(coords,n)
        count+=mult
        m=Derivative(mass,1)
        # n=12,t=4: t+1+2=7 exceeds the half-period. Use reflection
        # in the scalar gauge kernel; fermion t+1=5 is still below six.
        zero=undifferenced(n,m,aa,t)
        plus=undifferenced(n,m,aa,t+1)
        minus=undifferenced(n,m,aa,t-1)
        for i in range(2):
            for j in range(3):
                v=(plus[i][j]-minus[i][j])/2 if j<2 else zero[i][j]
                total[i][j]=total[i][j]+v*Fraction(mult,n**3)
    assert count==n**3
    return total


# Periodic scalar inverse is even about N/2. This wrapper is used only
# for the Laurent shifts in undifferenced(), never to remove a mode.
_gauge_time_unfolded=gauge_time
def gauge_time(n,cg,t):
    t%=n
    if t>n//2:
        g,dg=_gauge_time_unfolded(n,cg,n-t)
        return g,-dg
    return _gauge_time_unfolded(n,cg,t)


def spin_trace(word):
    odd=set(); sign=1
    for i in word:
        sign*=(-1)**sum(j>i for j in odd)
        odd.symmetric_difference_update((i,))
    return 0 if odd else sign


def monomial(indices,coefficient=1):
    exponents=[0]*8
    for i in indices:
        exponents[i]+=1
    return {tuple(exponents):coefficient} if coefficient else {}


def add(*polys):
    ans=Counter()
    for p in polys:
        for k,v in p.items():
            ans[k]+=v
    return {k:v for k,v in ans.items() if v}


def scale(p,c):
    return {k:c*v for k,v in p.items() if c*v}


def multiply(p,q):
    ans=Counter()
    for a,c in p.items():
        for b,d in q.items():
            ans[tuple(x+y for x,y in zip(a,b))]+=c*d
    return {k:v for k,v in ans.items() if v}


def verify_spin_polynomials():
    planes=list(combinations(range(4),2))
    def curvature_numerator(a,b,u,v):
        out={}
        for i,j,coef in [(a,u,int(b==v)),(a,v,-int(b==u)),
                         (b,u,-int(a==v)),(b,v,int(a==u))]:
            out=add(out,monomial([i,j,4+a,4+b,4+u,4+v],coef))
        return out
    magnetic={}; electric={}
    for a,b in planes:
        p=curvature_numerator(a,b,a,b)
        if a:
            magnetic=add(magnetic,p)
        else:
            electric=add(electric,p)
    cross=multiply(monomial([0,4]),magnetic)
    expected=[
        [{},add(magnetic,electric),{}],
        [add(magnetic,scale(electric,-1)),{},{}],
        [{},scale(electric,-1),scale(cross,-1)],
        [electric,{},{}],
        [add(magnetic,electric),{},{}],
        [{},add(magnetic,scale(electric,-1)),scale(cross,-2)],
    ]
    actual=[]; evaluations=0
    for op in ('S','T','chi'):
        for row in ((),(0,)):
            values=[{}, {}, {}]
            for a,b in planes:
                sign,gs=((1,(a,b,0)) if op=='S' else
                         ((1,(b,)) if a==0 else (0,())) if op=='T' else
                         (1,(a,b)))
                for u,v in planes:
                    cov=curvature_numerator(a,b,u,v)
                    values[0]=add(values[0],scale(cov,-sign*spin_trace(row+gs+(u,v))))
                    values[1]=add(values[1],scale(cov,-sign*spin_trace(row+gs+(0,u,v))))
                    for j in (1,2,3):
                        values[2]=add(values[2],scale(multiply(cov,monomial([j,4+j])),
                                      -sign*spin_trace(row+gs+(j,u,v))))
                    evaluations+=5
            actual.append(values)
    assert actual==expected
    return evaluations


def contains(box,value):
    assert value.b==0
    return box.lo*value.a.denominator <= value.a.numerator*UNIT <= box.hi*value.a.denominator


def rational_record(x):
    assert x.b==0
    # Store the complete integers in hexadecimal. Several exact derivatives
    # exceed Python's decimal conversion guard; no digits are discarded.
    return {'numerator_hex':hex(x.a.numerator),'denominator_hex':hex(x.a.denominator)}


def main():
    spin_count=verify_spin_polynomials()
    cases=[]
    for scaled in (-8,0,8):
        exact=exact_period_twelve(Fraction(scaled,12**4))
        enclosed=matrix(12,scaled)
        values=[]
        for i in range(2):
            for j in range(3):
                assert contains(enclosed[i][j].v,exact[i][j].v)
                assert contains(enclosed[i][j].d,exact[i][j].d)
                values.append({'row':i+1,'column':('s','tau','c')[j],
                               'value':rational_record(exact[i][j].v),
                               'mass_derivative':rational_record(exact[i][j].d)})
        cases.append({'period':12,'separation':4,'mass':str(Fraction(scaled,12**4)),
                      'all_spatial_modes':12**3,'full_six_entries':values,'passed':True})
        print('PASS exact full N=12, t=4, mass',str(Fraction(scaled,12**4)),flush=True)
    own=Path(__file__).read_bytes()
    certificate={
        'scope':'Exact Clifford polynomial identities and complete rational period-twelve thermal kernels; no interacting Haar integral',
        'clifford_word_evaluations':spin_count,'full_source_planes':6,'spinor_components':4,
        'adjoint_colors':3,'original_sites_per_case':12**4,
        'original_majorana_generators_per_case':12*12**4,
        'arithmetic':'Exact Q(sqrt(3)) and rational first mass derivatives; all final coefficients rational',
        'cases':cases,'passed':True,
        'checker_git_blob':hashlib.sha1(b'blob '+str(len(own)).encode()+b'\0'+own).hexdigest(),
    }
    Path(__file__).with_name('original_ward_formula_certificate.json').write_text(json.dumps(certificate,indent=2)+'\n')


if __name__=='__main__':
    main()
