"""Interval enclosure of the zero-coupling physical Ward matrix at t/N=1/4."""
from fractions import Fraction as F
from itertools import combinations_with_replacement
from math import factorial,prod
from collections import Counter
from pathlib import Path
from runpy import run_path

import numpy as np

intervals = run_path(str(Path(__file__).with_name('certify_separated_ward.py')))
Box, add_axis = intervals['Box'], intervals['add_axis']


def atan_bounds(n, l):
    terms=[F((-1)**i,(2*i+1)*n**(2*i+1)) for i in range(l+1)]
    a,b=sum(terms[:-1]),sum(terms)
    return min(a,b),max(a,b)


def pi_ball():
    a,b=atan_bounds(5,30)
    c,d=atan_bounds(239,12)
    return Box(np.nextafter(float(16*a-4*d),-np.inf),np.nextafter(float(16*b-4*c),np.inf))


def exponential(s):
    z=s/256
    assert np.min(z.lo)>=0 and np.max(z.hi)<1
    term=Box(1)
    series=Box(1)
    for j in range(1,20):
        term=-term*z/j
        if j==19: upper=series.hi
        series+=term
    value=Box(series.lo,upper)
    for _ in range(8): value=value*value
    return value


def evaluate():
    cutoff=32
    points=np.array([n for n in combinations_with_replacement(range(cutoff+1),3) if any(n)])
    mult=Box(np.array([6*2**sum(x>0 for x in n)//prod(factorial(v) for v in Counter(n).values()) for n in points]))
    pi=pi_ball()
    rsq=np.sum(points*points,axis=1)
    root=Box(np.nextafter(np.sqrt(rsq),-np.inf),np.nextafter(np.sqrt(rsq),np.inf))
    s=2*pi*root
    p=exponential(s/2)
    h=s*p/(1-p*p)
    mix=s*s*p/(1+p*p)
    fourth=(2*pi)*(2*pi)*(2*pi)*(2*pi)*Box(np.sum(points**4,axis=1))
    shift=(s*s*s*s+fourth)/8
    tail=F(26*11**5,2)*(cutoff+1)**7/F(20)**(cutoff+1)/(1-F(2,20))
    assert F(cutoff+2,cutoff+1)**7<2 and tail<F(1,10**20)
    remain=Box(0,1e-20)
    hc=Box(.5)+add_axis(mult*h)+remain
    tc=-(add_axis(mult*mix)+remain)
    mc=-(add_axis(mult*h*shift)+remain)/hc
    assert 4.51272899434 < hc.lo and hc.hi < 4.51272899436
    assert -36.84492930255 < tc.lo and tc.hi < -36.84492930250
    assert -2906.906195384 < mc.lo and mc.hi < -2906.906195377
    for name,v in [('chi temporal',hc),('T scalar',tc),('bare root',mc)]:print(name,str(v))
    return hc,tc,mc

if __name__=='__main__': evaluate()
