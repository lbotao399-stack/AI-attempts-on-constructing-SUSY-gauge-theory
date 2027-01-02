"""Enumerate ordered integration-by-parts histories and check the primed contact."""
from collections import Counter
from fractions import Fraction as Q
from math import prod, factorial
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from matrix import add, block, ident, mul, scale


def histories(n):
    counts=Counter()
    def step(terms,tests):
        first=next((i for i,a in enumerate(terms) if len(a)==1),None)
        if first is None:
            counts[tuple(sorted(map(tuple,map(sorted,terms)))),tuple(sorted(tests))]+=1
            return
        one=terms[first]
        remaining=terms[:first]+terms[first+1:]
        step(remaining,tests+one)
        for i,term in enumerate(remaining):
            step(remaining[:i]+[term+one]+remaining[i+1:],tests)
    step([(i,) for i in range(n)],())
    for (blocks,tests),count in counts.items():
        assert sorted([x for b in blocks for x in b]+list(tests))==list(range(n))
        assert count==prod(len(b)-1 for b in blocks)
    if n%2==0:
        assert sum(v for (blocks,tests),v in counts.items() if len(blocks)==n//2)==factorial(n)//(2**(n//2)*factorial(n//2))
    return len(counts)


def primed():
    # D' D^{-1} D' - D' with a noncommuting perturbation.
    d=[[2,1],[1,1]]
    inv=[[1,-1],[-1,2]]
    assert mul(d,inv)==ident(2)
    for k in range(-4,5):
        delta=scale([[0,3],[3,2]],Q(k,7))
        dp=add(d,delta)
        assert add(mul(dp,inv,dp),scale(dp,-1))==add(delta,mul(delta,inv,delta))
        assert mul(dp,inv)==add(ident(2),mul(delta,inv))


if __name__=='__main__':
    primed()
    assert [histories(n) for n in range(9)]==[1,1,2,5,15,52,203,877,4140]
    print("Every contact partition through eight derivatives and nine primed matrix tests passed.")

