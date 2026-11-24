"""Strict angular-uniform Ward residual on the regular three-spatial-half-turn flats."""
from fractions import Fraction as Q
from pathlib import Path
from runpy import run_path

import numpy as np

lib=run_path(str(Path(__file__).with_name('certify_separated_ward.py')))
Box,cos_table=lib['Box'],lib['cos_table']


def power(v,n):
    out=Box(1)
    for _ in range(n): out=out*v
    return out


def root(v):
    assert np.all(v.lo>=0)
    return Box(np.nextafter(np.sqrt(v.lo),-np.inf),np.nextafter(np.sqrt(v.hi),np.inf))


def run():
    m=Box((Box(-1)/5800).lo,(Box(-1)/6000).hi)
    cosine=cos_table()
    a=1-cosine[1]
    assert (3*a).lo>0.014 and (1-cosine[3]).lo>0.04
    # For nonzero charged modes the minimum of w(1+m)/(1+m+w) is at w=.014.
    low=Q(14,1000)*Q(5799,5800)/(Q(5799,5800)+Q(14,1000))
    assert 1+low>(Q(85,100)+Q(100,85))/2 and Q(85,100)**32<Q(1,100)
    assert Q(8*7,2)*Q(5800,5799)<36
    assert (1-Q(1,100)**2-Q(1,100))/(1+Q(1,100))**4>Q(94,100)
    assert Q(5,7)/(1-Q(1,100))**2<Q(74,100)
    assert 2*Q(4,100)**2>Q(14,5800)+Q(1,5800)**2
    w=3*a
    u=1+m+w
    d=m+(w*w+3*a*a-m*m)/(2*u)
    eg=1+w
    ef=u-d
    sg=root(eg*eg-1)
    sf=root(ef*ef-1)
    rg=Box(1)/(eg+sg)
    rf=Box(1)/(ef+sf)
    ag,bg=power(rg,15),power(rg,17)
    af,bf=power(rf,15),power(rf,17)
    amax=Box(1)/(1-power(rg,32))
    fmax=Box(1)/(1-power(rf,32))
    ig,iff=Box(1)/sg,Box(1)/sf
    delta=iff-ig
    absdelta=max(abs(float(delta.lo)),abs(float(delta.hi)))
    M=12*a*(1-a/2)*(1-a/2)
    H=M*amax*fmax*((ig+iff)*(ag*af+bg*bf)+absdelta*(ag*bf+bg*af))/(4*u)
    print('Lowest charged d',str(d),'upper weight',float(H.hi))
    assert d.lo>-0.000037 and H.hi<0.0017
    minus=8*Q(37,10**6)*Q(17,10**4)/32**3
    assert Q(5800,5799)**16<Q(1003,1000) and Q(1000,2006)>Q(49,100)
    neutral=Q(49,100)/(6000*32**4)
    assert (neutral-2*minus)/3>Q(15,10**12)
    print('Three-color mean residual lower bound',Q(15,10**12))

if __name__=='__main__': run()
