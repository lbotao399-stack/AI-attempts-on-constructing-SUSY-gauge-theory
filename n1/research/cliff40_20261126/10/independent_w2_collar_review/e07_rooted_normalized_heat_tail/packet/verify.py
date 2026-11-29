from fractions import Fraction as F
from math import isqrt

def root(k):
    a,b=isqrt(k.numerator),isqrt(k.denominator)
    assert F(a*a,b*b)==k
    return F(a,b)

def check():
    qs={0:F(1),1:F(1,4),2:F(1,64)}
    rows=[((0,0),F(2)),((2,0),F(4)),((0,1),F(5)),((2,2),F(32))]
    w={n:h*qs[n[0]]*qs[n[1]] for n,h in rows}
    z=sum(w.values())
    event=lambda n:any(i>1 for i in n)
    raw=sum(v for n,v in w.items() if event(n))
    c=[sum(v for n,v in w.items() if n[e]>1)/z for e in range(2)]
    assert raw/z<c[0]+c[1] and c[0]!=c[1]
    d=root(qs[2])**-1-1
    pos_soft=lambda e:sum(v*(root(qs[n[e]])**-1-1) for n,v in w.items())/z
    all_soft=sum(v*(root(qs[n[0]]*qs[n[1]])**-1-1) for n,v in w.items())/z
    assert raw/z<sum(pos_soft(e) for e in range(2))/d<all_soft/d
    for e in range(2): assert c[e] <= pos_soft(e)/d
    # Tilt just one position, never both positions or H.
    for e in range(2):
        zsoft=sum(h*root(qs[n[e]])*qs[n[1-e]] for n,h in rows)
        assert zsoft/z-1==pos_soft(e)
    print('PASS exact position-specific count, frozen-H soft heat, shared-position block overlap')
if __name__=='__main__':check()
