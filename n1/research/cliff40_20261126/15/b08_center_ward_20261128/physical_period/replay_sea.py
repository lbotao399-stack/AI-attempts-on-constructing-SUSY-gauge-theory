"""Replay balanced same-field trace probes and the independent-phase variance majorant."""
from collections import defaultdict
from fractions import Fraction
import lzma
import math
from pathlib import Path
import numpy as np

from sea_quadrature import read

HERE=Path(__file__).resolve().parent


def variance_bound():
    # Bound E|f(H)+1|² per component by the exact dyadic low-rank sum.
    F=Fraction
    total=F(121,100)
    for j in range(10):
        x=F(22,7)*(F(1,2**j)+F(1,2592))/8
        square_root=F(math.isqrt(x.numerator*10**12//x.denominator)+1,10**6)
        assert square_root**2>=x
        probability=min(1,F(11,4)*(F(1,36)+square_root)**4)
        old=F(11,10)+F(7,5)*j
        total+=((old+F(7,5))**2-old**2)*probability
    assert total<6


def main():
    variance_bound()
    groups=defaultdict(dict)
    with lzma.open(HERE/'sea_probes.xz','rt') as stream:
        for row in read(stream):
            assert row['degree']==96 and row['gap']>1/600
            assert row['max_imag']<1e-10 and row['lower']<=row['upper']+1e-6
            group=groups[row['n'],row['hot'],row['m']]
            assert row['noise'] not in group
            group[row['noise']]=[row['lower'],row['upper']]
    assert len(groups)==8 and all(len(g)==64 for g in groups.values())
    for n in (36,39):
        for hot in (0,1):
            a,b=(groups[n,hot,m] for m in (-1/2592,1/2592))
            assert a.keys()==b.keys()
            lo=np.mean([a[i][0]-b[i][1] for i in a])
            hi=np.mean([a[i][1]-b[i][0] for i in a])
            print('mass difference',n,hot,math.floor(lo),math.ceil(hi))
        for m in (-1/2592,1/2592):
            cold,hot=(groups[n,i,m] for i in (0,1))
            assert cold.keys().isdisjoint(hot.keys())
            lo_c,hi_c=np.mean(list(cold.values()),axis=0)
            lo_h,hi_h=np.mean(list(hot.values()),axis=0)
            radius=math.ceil(math.sqrt(300*(12*n**4)/64))
            print('cold minus hot',n,'positive' if m>0 else 'negative',
                  math.floor(lo_c-hi_h),math.ceil(hi_c-lo_h),'ideal radius',radius)
            assert lo_c-hi_h>radius
    print('512 projected log quadratures, matched endpoint probes, and rational variance bound passed.')


if __name__=='__main__':
    main()
