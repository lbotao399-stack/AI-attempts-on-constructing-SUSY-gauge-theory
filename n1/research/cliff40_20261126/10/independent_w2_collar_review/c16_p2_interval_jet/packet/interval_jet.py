"""Exact rational interval enclosure for four common raw Taylor columns."""
from fractions import Fraction as F
from itertools import product
AXES=((0,0),(0,1),(1,0),(1,1),(2,0),(2,1))
def interval(x):
    if type(x) is not tuple or len(x)!=2 or not all(type(p) is F for p in x):
        raise ValueError("need a pair of exact rational endpoints")
    a,b=x
    if a>b: raise ValueError("reversed enclosure")
    return a,b
def point(a):
    return F(a),F(a)
def sub(a,b):
    return a[0]-b[1],a[1]-b[0]
def mul(a,b):
    v=[x*y for x,y in product(a,b)]
    return min(v),max(v)
def solve(raw):
    if set(raw)!={0,1,2,3} or any(set(v)!=set(AXES) for v in raw.values()):
        raise ValueError("expected x^0..x^3 × 6 Taylor coefficient slots")
    raw={j:{k:interval(x) for k,x in v.items()} for j,v in raw.items()}
    divisor=raw[0]
    z=divisor[(0,0)]
    if z[0]<=0: raise ValueError("positive denominator lower bound required")
    inv=(1/z[1],1/z[0])
    out={}
    for j in (1,2,3):
        coeff={}
        for s,k in AXES:
            r=raw[j][(s,k)]
            for a,b in AXES[1:]:
                if a<=s and b<=k:
                    r=sub(r,mul(divisor[(a,b)],coeff[(s-a,k-b)]))
            coeff[s,k]=mul(r,inv)
        out[j]=coeff
    return out
def test():
    a=F(1,1000)
    # Two positive atoms, outward center moment and independently varied raw signs.
    raw={j:{k:point(0) for k in AXES} for j in (0,1,2,3)}
    raw[0][0,0]=point(2)
    raw[1][0,1]=(-2*a,2*a)
    raw[1][2,0]=(-a,a)   # ss Taylor coefficient = original U/2
    e=solve(raw)
    assert e[1][0,1]==(-a,a)
    assert mul(point(2),e[1][2,0])==(-a,a)
    for sign in (-1,1):
        r={j:{k:point(sum(x**j*((1,c,0,0,c/2,F(1,2))[i])
                          for x,c in ((-a,-F(sign)),(a,F(sign)))))
              for i,k in enumerate(AXES)} for j in (0,1,2,3)}
        q=solve(r)
        assert q[1][0,1]==point(sign*a)
        assert q[1][2,0]==point(sign*a/2)
        assert all(lo<=p<=hi for kk,(lo,hi) in e[1].items() for p in q[1][kk])
    raw[0][0,0]=(F(0),F(2))
    try:solve(raw)
    except ValueError:pass
    else:raise AssertionError("singular denominator accepted")
    print("Exact interval enclosure and opposite centered tilts PASS; nonpositive denominator rejected")
if __name__=='__main__':test()
