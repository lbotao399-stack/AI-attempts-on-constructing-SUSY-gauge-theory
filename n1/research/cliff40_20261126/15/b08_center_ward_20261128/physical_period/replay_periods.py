"""Replay both physical masses, exact directed interval products and the one-link quadrature."""
import base64
from collections import defaultdict
from fractions import Fraction
import gzip
import json
from pathlib import Path
import zlib

import numpy as np
from conditional import read_records, summarize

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


def summarize_file(path):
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
    summarize_file(HERE/'validation.rows.gz')
