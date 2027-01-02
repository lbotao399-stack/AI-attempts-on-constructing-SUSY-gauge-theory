"""Exact finite Clifford, lift and neutral ordered-action tests in the stated spin frame."""
from itertools import product
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from channels import gamma, c, chir, axes, planes
from matrix import ident, mul, scale, tr, add


def lifts():
    for x,z in product((0,1),(2,3)):
        u,v=tr([ident(4)[x]]),tr([ident(4)[z]])
        dyad=add(mul(u,tr(v),c),mul(v,tr(u),c))
        expected=add(*(scale(h,mul(c,h)[x][z]) for h in gamma))
        assert scale(dyad,2)==expected
        for g in gamma:
            assert mul(g,dyad,g)==add(scale(g,mul(c,g)[x][z]),scale(dyad,-1))
    for i in axes:
        def total(a):
            return add(*(mul(gamma[i],gamma[j],a,gamma[j]) for j in axes if i!=j))
        for j in axes:
            assert total(gamma[j])==add(scale(ident(4),-4*int(i==j)),mul(gamma[j],gamma[i]))
        assert total(mul(gamma[i],chir))==scale(chir,3)


def neutral():
    def dyad(r,i,j,u,w):
        def entry(mu,s,t):
            return mul(c,gamma[mu])[j][s]*mul(c,gamma[r],gamma[mu])[i][t]
        return sum(entry(mu,u,w)-entry(mu,w,u) for mu in axes if mu!=r)
    # Independent profiles e1 and X4 e1, two equation directions e2 and e4.
    assert [dyad(r,0,0,1,3) for r in axes]==[0,0,-1j,-1]
    assert [dyad(r,0,0,3,1) for r in axes]==[0,0,1j,1]


if __name__=='__main__':
    lifts()
    neutral()
    print('Opposite-chirality dyads, four displacement directions, asymmetric shifts and central pole passed.')

