"""Rebuild the oriented spin paths and enclose the measured Wilson hopping moments."""
import argparse
from collections import defaultdict
from fractions import Fraction as F
from pathlib import Path

from hopping_loops import plan
from replay_mass_curve import records


def moments(path):
    expected={''.join(map(str,word)):weight for degree in (4,6) for word,weight in plan(degree)}
    result={}
    for digest,raw in records(path,True):
        head,*lines=raw.decode().splitlines()
        tag,n,seed,hot,sweeps,gap=head.split()
        key=tuple(map(int,(n,seed,hot,sweeps)))
        assert tag=='moments' and key not in result
        volume=key[0]**4
        seen=set()
        sums=defaultdict(int)
        weights=defaultdict(int)
        for line in lines:
            word,mult,total=line.split()
            weight=int(mult)
            assert word not in seen and expected[word]==weight
            seen.add(word)
            sums[len(word)]+=weight*int(total)
            weights[len(word)]+=abs(weight)
        assert seen==set(expected)
        vals={}
        for k in sums:
            mean=F(sums[k],volume*2**30)
            error=F(weights[k],2**27)
            vals[k]=(mean-error,mean+error)
        result[key]=digest.decode(),F(float.fromhex(gap)),vals
    return result


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('archive',type=Path)
    args=parser.parse_args()
    for key,(digest,gap,vals) in sorted(moments(args.archive).items()):
        print(key,'Tr(B^4)/V and Tr(B^6)/V in 1/1000',
              [(int(1000*v[0]//1),int(-(-1000*v[1]//1))) for v in vals.values()])
