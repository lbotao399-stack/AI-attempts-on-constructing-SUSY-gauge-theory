"""Reconstruct normalized Ward rows over complete time-translation orbits."""
import argparse
import base64
from collections import defaultdict
from fractions import Fraction
import lzma
from pathlib import Path
import zlib

from replay_periods import at_weight, determinant


def exact_bounds(rows):
    bounds={}
    for tag, *words in (s.split() for s in rows):
        if tag=='cert_row':
            channel=int(words[0])
            assert channel not in bounds
            values=tuple(Fraction(float.fromhex(v)) for v in words[1:])
            assert len(values)==4 and values[0]<=values[1] and values[2]<=values[3]
            bounds[channel]=values
    assert set(bounds)==set(range(3))
    return tuple(bounds[i] for i in range(3))


def coefficients(cold,hot,ch):
    def term(first,second):
        lo,hi=determinant(first[ch],second[1])
        return (lo,hi) if ch==0 else (-hi,-lo)
    x=term(cold,hot);y=term(hot,cold)
    return term(cold,cold),tuple(a+b for a,b in zip(x,y)),term(hot,hot)


def orbit_rows(path):
    fields=defaultdict(dict)
    with lzma.open(path,'rb') as f:
        for line in f:
            packed,crc=line.split()
            raw=zlib.decompress(base64.b64decode(packed,validate=True))
            assert zlib.crc32(raw)==int(crc)
            pair=[]
            for body in raw.decode().split('field ')[1:]:
                header,*rows=body.splitlines()
                n,seed,hot,sweep=map(int,header.split()[:4])
                mass=float(header.split()[4])
                assert abs(mass)==1/2592
                origin,=[int(x.split()[1]) for x in rows if x.startswith('time_origin ')]
                gap,=[Fraction(float.fromhex(x.split()[1])) for x in rows if x.startswith('spatial_gap ')]
                assert 0<=origin<n and gap>Fraction(1,2592)
                key=n,seed,hot,sweep,1 if mass>0 else -1
                assert origin not in fields[key]
                fields[key][origin]=gap,exact_bounds(rows)
                pair.append((key,origin))
            assert len(pair)==2 and pair[0][0][:-1]==pair[1][0][:-1]
            assert pair[0][0][-1]==-pair[1][0][-1] and pair[0][1]==pair[1][1]
    means={}
    for (n,seed,hot,sweep,sign),group in fields.items():
        assert set(group)==set(range(n)),(n,seed,sorted(group))
        assert len({v[0] for v in group.values()})==1
        key=(n,hot,sweep,sign)
        assert key not in means
        means[key]=tuple(tuple(sum(v[1][j][k] for v in group.values())/n
                               for k in range(4)) for j in range(3))
    return means


def main(path):
    averages=orbit_rows(path)
    assert averages
    for n,sweep,sign in sorted({(n,sweep,sign) for n,_,sweep,sign in averages}):
        cold,hot=(averages[n,i,sweep,sign] for i in (0,1))
        for ch,label in ((0,'den'),(2,'num')):
            poly=coefficients(cold,hot,ch)
            unit=10**18
            print(n,sweep,sign,label,'coefficient enclosures in 1e-18',
                  [(int((unit*a).__floor__()),int((unit*b).__ceil__())) for a,b in poly])
            print('equal effective weights',[(v*unit/4).__floor__() if i==0 else (v*unit/4).__ceil__()
                                             for i,v in enumerate(at_weight(poly,Fraction(1)))])


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('archive',type=Path)
    main(parser.parse_args().archive)
