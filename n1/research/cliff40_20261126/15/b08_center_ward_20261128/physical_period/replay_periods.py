"""Replay both physical masses, exact directed interval products and the one-link quadrature."""
import base64
from collections import defaultdict
from fractions import Fraction
import gzip
import json
from pathlib import Path
import zlib


HERE=Path(__file__).resolve().parent


def enclosure(values):
    return [Fraction(float(x)) for x in values]


def cross(left, right):
    products=[l*r for l in left for r in right]
    return min(products),max(products)


def determinant(first, second):
    pos=cross(first[:2],second[2:])
    neg=cross(first[2:],second[:2])
    return pos[0]-neg[1],pos[1]-neg[0]


def mixture_coefficients(cold, hot, channel):
    """Coefficients in increasing powers of the hot-to-cold weight ratio."""
    def ordered(left, right):
        lo, hi = determinant(enclosure(left[channel]), enclosure(right[1]))
        return (lo, hi) if channel == 0 else (-hi, -lo)

    forward = ordered(cold, hot)
    reverse = ordered(hot, cold)
    return (ordered(cold, cold), tuple(x+y for x, y in zip(forward, reverse)),
            ordered(hot, hot))


def at_weight(coefficients, weight):
    assert weight >= 0
    return tuple(a + weight*(b + weight*c) for a, b, c in zip(*coefficients))


def check_mixtures(fields):
    assert set(fields) == {(n, sign/2592) for n in (36, 39) for sign in (-1, 1)}
    for (n, mass), group in sorted(fields.items()):
        cold, hot = (group[i][0]['cert'] for i in (0, 1))
        numerator = mixture_coefficients(cold, hot, 2)
        den = mixture_coefficients(cold, hot, 0)
        if n == 39:
            floor = Fraction(8, 10**15)
            assert all(term[0] > mult*floor for term, mult in zip(numerator, (1, 2, 1)))
        else:
            left, right = Fraction(4, 3), Fraction(3, 2)
            assert numerator[0][0] > 0 > numerator[2][1]
            assert at_weight(numerator, left)[0] > 0 > at_weight(numerator, right)[1]
            assert den[2][1] < 0
            # Concavity of D(r) - floor*(1+r)^2 extends both endpoint tests.
            floor = Fraction(7, 10**14)
            for weight in (left, right):
                assert at_weight(den, weight)[0] > floor*(1+weight)**2
        print(n, 'positive' if mass > 0 else 'negative', 'mixture bounds passed')


def summarize_file(path):
    import numpy as np
    from conditional import read_records, summarize
    fields=defaultdict(dict)
    with gzip.open(path,'rb') as archive:
        for line in archive:
            coded,crc=line.split()
            raw=zlib.decompress(base64.b64decode(coded,validate=True))
            assert int(crc)==zlib.crc32(raw)
            record,=read_records(raw.decode().splitlines())
            result=summarize(record)
            gap=Fraction(float.fromhex(record['gap_hex']))
            assert gap>Fraction(1,600) and len(record['cert'])==3
            assert np.shape(record['cert'])==(3,4)
            for row,bounds in zip(result['rows'],record['cert']):
                assert bounds[0]<=row[0]<=bounds[1] and bounds[2]<=row[1]<=bounds[3]
            n,m,hot=result['n'],result['m'],result['hot']
            assert hot not in fields[n,m]
            fields[n,m][hot]=(record,result)
    assert len(fields)==4 and all(set(v)=={0,1} for v in fields.values())
    for (n,m),group in sorted(fields.items()):
        signs=[]
        for i,j in [(0,0),(0,1),(1,0),(1,1)]:
            left=group[i][0]['cert'];right=group[j][0]['cert']
            den=determinant(enclosure(left[0]),enclosure(right[1]))
            # P = s2*tau1 - s1*tau2.
            neg_num=determinant(enclosure(left[2]),enclosure(right[1]))
            num=(-neg_num[1],-neg_num[0])
            signs.append(('+' if den[0]>0 else '-' if den[1]<0 else '?',
                          '+' if num[0]>0 else '-' if num[1]<0 else '?'))
        print(n,'positive' if m>0 else 'negative','(D,P)',signs)
    return fields


if __name__=='__main__':
    check_mixtures(summarize_file(HERE/'validation.rows.gz'))
