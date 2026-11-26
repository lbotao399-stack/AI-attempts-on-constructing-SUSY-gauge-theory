from fractions import Fraction as F
import sympy as s
m=s.symbols("m")
def P(xs):
    return s.Poly(sum(s.Rational(str(x))*m**i for i,x in enumerate(xs)),m,domain=s.QQ)
def positive(poly,lo,hi):
    lo,hi=map(lambda x:s.Rational(str(x)),(lo,hi))
    return poly.eval(lo)>0 and poly.eval(hi)>0 and (lo==hi or poly.count_roots(lo,hi)==0)
def ratio_bounds(k,V,rho,eta,terms=24):
    """Exact rational outward enclosure for the coupling and Taylor ratios."""
    rho,eta=F(str(rho)),F(str(eta))
    if k not in (1,2) or not isinstance(V,int) or V<=0 or rho<0 or eta<0 or terms<1:
        raise ValueError("invalid coupling envelope")
    x=6*k*V*rho
    n=1
    while x>n:
        n*=2
    y=x/n
    total=term=F(1)
    for j in range(1,terms+1):
        term=term*y/j
        total+=term
    next_term=term*y/(terms+1)
    upper=(total+next_term/(1-y/(terms+2)))**n
    return 1/upper,(1+eta)*upper

def certify(q0,q1,q2,bounds,err,lo,hi,sign):
    a,b=map(lambda x:s.Rational(str(x)),bounds)
    q0,err=map(lambda x:s.Rational(str(x)),(q0,err))
    if not (0<a<=b and q0>0 and err>=0 and F(str(lo))<=F(str(hi)) and sign in (-1,1)):
        raise ValueError("invalid envelope or interval")
    c,d=(a+b)/2,(b-a)/2
    q2=P(q2)
    signal=sign*c*P(q1)-P([err])
    return bool(positive(q2,lo,hi) and positive(signal,lo,hi) and positive(signal**2-d*d*q0*q2,lo,hi))
if __name__=="__main__":
    assert ratio_bounds(2,6**4,0,"1/100")== (1,F(101,100))
    a,z=ratio_bounds(1,1,"1/6",0)
    assert F(3678,10000)<a<F(3679,10000) and F(27182,10000)<z<F(27183,10000)
    b=("99/100","102/100")
    assert certify(1,[1],[1],b,"1/100",-1,1,1)
    assert certify(1,[0,1],[0,0,1],b,"1/100",-1,-1,-1)
    assert certify(1,[0,1],[0,0,1],b,"1/100",1,1,1)
    assert not certify(1,[0,1],[0,0,1],b,"1/100",-1,1,1)
    assert not certify(1,["1/50"],[1],b,"1/100",-1,1,1)
    assert not certify(1,[1,0,-1],[1],b,"1/100",-2,2,-1)
    print("8/8 exact synthetic controls passed (not physical moment evidence)")
