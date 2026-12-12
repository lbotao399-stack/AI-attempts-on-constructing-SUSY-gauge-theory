#!/usr/bin/env python3
"""Finite exact algebra: alignment jets and two-stage normalized mass derivatives."""
from fractions import Fraction as F
from itertools import product
from sympy import symbols, diff, expand

t, u, w = symbols("t u w")
n = 0
for b1, b2, q1, q2 in product(range(-1, 2), repeat=4):
    b = b1*t+b2*t*t
    third = b2+q1*t
    raw = (3+q1*t+q2*t*t)*(u-b)**2 + third*(u-b)**3
    g = expand(raw.subs(u, w+b))
    assert expand(diff(g,w).subs(w,0)) == 0
    for k in (1,2):
        dg = diff(g,t,k)
        assert expand(diff(dg,w).subs(w,0)) == 0
        p = expand(dg-dg.subs(w,0)).as_poly(w)
        assert p.coeff_monomial(w)==0 and p.coeff_monomial(1)==0
    n += 1

def jets(weights, marks, second):
    ss=sum(weights)
    ds=sum(w*x for w,x in zip(weights,marks))
    dds=sum(w*(x*x+y) for w,x,y in zip(weights,marks,second))
    return ss, ds, dds

m = 0
for a,b,c,d in product(range(-2,3),repeat=4):
    # Independent state j is the second-link coordinate, and index k is
    # the first-link coordinate. Phase weights are exact rational jets.
    g=(a,b,c)
    f=((b+c,a-d),(c-d,a+b),(a-c,b-d))
    w0=(F(1,3),F(3,4),F(4,5))
    w1=((F(1),F(2)),(F(3),F(2)),(F(5),F(1)))
    unit=((F(0),F(1)),(F(2),F(0)),(F(3),F(1)))
    payload=[jets(w1j,fj,sj) for w1j,fj,sj in zip(w1,f,unit)]
    means=[d1/z for z,d1,d2 in payload]
    hess=[d2/z-(d1/z)**2 for z,d1,d2 in payload]
    w_full=[w*z for w,(z,d1,d2) in zip(w0,payload)]
    j0=jets(w0,g,(a,b,d))
    jj=jets(w_full,[gj+fj for gj,fj in zip(g,means)],[gj+hj for gj,hj in zip((a,b,d),hess)])
    direct=jets([x*y for x,yss in zip(w0,w1) for y in yss],
        [x+y for x,yss in zip(g,f) for y in yss],
        [x+y for x,yss in zip((a,b,d),unit) for y in yss])
    assert jj==direct
    actual_mean=jj[1]/jj[0]
    ref_mean=j0[1]/j0[0]
    of_g=sum(x*y for x,y in zip(w_full,g))/sum(w_full)
    of_f=sum(x*y for x,y in zip(w_full,means))/sum(w_full)
    assert actual_mean-ref_mean==(of_g-ref_mean)+of_f
    m += 1
print(f"R168 twice-retained: {n} exact aligned stationarity fixtures, {m} normalized two-stage derivative jets PASS")
