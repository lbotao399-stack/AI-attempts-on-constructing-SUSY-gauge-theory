"""Check the irrational mass, the same-field coercivity and every signed Ward product."""
from collections import defaultdict
from fractions import Fraction
import argparse
import lzma
from pathlib import Path

from replay_orbits import exact_bounds
from replay_periods import determinant


def log_bounds(n):
    def series(x):
        a=(x-1)/(x+1)
        low=2*sum(a**(2*j+1)/(2*j+1) for j in range(30))
        return low,low+2*a**61/(61*(1-a*a))
    k=n.bit_length()-1
    a,b=series(Fraction(2))
    c,d=series(Fraction(n,2**k))
    return k*a+c,k*b+d


def products(rows):
    den=determinant(rows[0],rows[1])
    low,high=determinant(rows[2],rows[1])
    return den,(-high,-low)


def read(paths):
    fields=defaultdict(dict)
    for path in paths:
        content=lzma.decompress(path.read_bytes()).decode()
        groups=content.split('running_field ')
        assert not groups[0].strip()
        for group in groups[1:]:
            header,*body=group.splitlines()
            n,seed,hot,sweeps,origin,left,right,floor=header.split()
            n,seed,hot,sweeps,origin=map(int,(n,seed,hot,sweeps,origin))
            left,right,floor=(Fraction(float.fromhex(x)) for x in (left,right,floor))
            assert n in (36,45) and seed==30000000+100*n+hot and hot in (0,1)
            assert sweeps==48 and 0<=origin<n and left<=right and floor+left>0
            lo,hi=log_bounds(n)
            small,large=Fraction(3,25)/hi,Fraction(3,25)/lo
            sign=1 if left>0 else -1
            if sign<0: small,large=-large,-small
            assert left<=small<=large<=right
            solves=[s.split() for s in body if s.startswith('solve ')]
            residuals=[s.split() for s in body if s.startswith('cert_residual ')]
            assert [int(s[2]) for s in solves]==list(range(4))
            assert [int(s[1]) for s in residuals]==list(range(4))
            assert all(0<=Fraction(float.fromhex(s[2]))<Fraction(1,10**10) for s in residuals)
            field=fields[n,hot,sign]
            assert origin not in field
            field[origin]=exact_bounds(body)
    assert fields, "Empty Ward archive"
    return fields


def replay(paths, complete):
    fields=read(paths)
    if complete:
        assert set(fields)=={(n,h,s) for n in (36,45) for h in (0,1) for s in (-1,1)}
    scales=10**18
    for (n,hot,sign),origins in sorted(fields.items()):
        assert origins.keys()==fields[n,hot,-sign].keys()
        if complete:
            assert set(origins)==set(range(n))
        avg=tuple(tuple(sum(row[ch][j] for row in origins.values())/len(origins)
                        for j in range(4)) for ch in range(3))
        den,num=products(avg)
        def units(bounds):
            low,high=bounds
            return (low*scales//1,-(-high*scales//1))
        print(n,hot,sign,'origins',len(origins),'D',units(den),'P',units(num))
    return fields


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('archive',nargs='+',type=Path)
    parser.add_argument('--complete',action='store_true',help='require complete time-translation orbits')
    args=parser.parse_args()
    if not __debug__: raise RuntimeError('Enable exact certificate assertions')
    replay(args.archive,args.complete)
