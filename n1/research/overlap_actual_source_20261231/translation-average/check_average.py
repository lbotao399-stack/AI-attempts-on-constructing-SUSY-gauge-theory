"""Exact rational regression/mutations of the four-dimensional residue scalar
average and actual positional (Koszul) coefficient exponential. Finite checks
support but do not prove the universal Lean theorems.
"""
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
from math import factorial

ZERO = Q(0)
ONE = Q(1)

# A letter = (oddness, tag, 4-integer profile-translation coordinate).
def shift(w, d):
    return tuple((p, t, tuple(xi+di for xi, di in zip(x,d))) for p,t,x in w)


def residues(m):
    return tuple(product(range(m), repeat=4))


def average(m, C, reps=None, denominator=None):
    reps = residues(m) if reps is None else tuple(reps)
    den = m**4 if denominator is None else denominator
    @lru_cache(None)
    def P(w):
        return sum((C(shift(w,r)) for r in reps), ZERO)/den
    return P


def splits(w):
    for mask in range(1 << len(w)):
        removed = [i for i in range(len(w)) if mask >> i & 1]
        kept = [i for i in range(len(w)) if not(mask >> i & 1)]
        crossed = sum(w[i][0] and w[j][0] for i in kept for j in removed if i<j)
        yield (-1 if crossed % 2 else 1), tuple(w[i] for i in removed), tuple(w[i] for i in kept)


def conv(F,G):
    @lru_cache(None)
    def H(w):
        return sum((s*F(r)*G(k) for s,r,k in splits(w)), ZERO)
    return H


def unit(w):
    return ONE if not w else ZERO


def exp_coeff(D):
    powers = [unit]
    @lru_cache(None)
    def E(w):
        while len(powers)<=len(w):
            powers.append(conv(D,powers[-1]))
        return sum((powers[n](w)/factorial(n) for n in range(len(w)+1)),ZERO)
    return E


def neg(F): return lambda w: -F(w)


def source_scalar(m):
    def C(w):
        if not w or sum(p for p,t,x in w)%2 or len(w)>2: return ZERO
        return Q(sum((1+t)*sum((j+1)*(xi%m) for j,xi in enumerate(x)) for p,t,x in w),len(w)+1)
    return C


def nonscalar(w):
    if not w: return ONE
    if sum(p for p,t,x in w)%2: return ZERO
    anchor=w[0][2]
    return Q(1+sum(t+sum((xi-ai)**2 for xi,ai in zip(x,anchor)) for p,t,x in w),len(w)+1)


def run():
    x=(0,1,-2,3); y=(2,-1,0,-4)
    a=(False,1,x); b=(False,2,y); u=(True,3,x); v=(True,4,y)
    words=[(),(a,),(a,a),(a,b),(u,v),(u,v,u,v),(u,a,v),(v,v,a)]
    shifts=[(1,0,-2,3),(-7,5,8,-11),(0,0,0,1),(0,0,0,0)]
    count=0
    for m in range(1,5):
        C=source_scalar(m)
        PC=average(m,C)
        reps=residues(m)
        alternative=[tuple(ri+m*(j+1)*(1+sum(r))*(-1 if j%2 else 1) for j,ri in enumerate(r)) for r in reps]
        PC_alt=average(m,C,alternative)
        old=conv(exp_coeff(neg(C)),nonscalar)
        new=conv(exp_coeff(neg(PC)),nonscalar)
        D=lambda w:C(w)-PC(w)
        corrected=conv(exp_coeff(D),old)
        # K abstract connected coefficient satisfying written coboundary.
        # This does not assert K=log Z; that is a separate theorem.
        K=lambda w:nonscalar(w)-C(w)
        PK=average(m,K)
        assert len(reps)==m**4 and average(m,lambda _:ONE)(())==ONE
        for w in words:
            assert PC(w)==PC_alt(w)
            assert new(w)==corrected(w)
            assert C(w)-PC(w)==PK(w)-K(w)
            for d in shifts:
                q=shift(w,d)
                assert PC(q)==PC(w)
                assert new(q)==new(w)
                assert K(q)-K(w)==C(w)-C(q)
                count+=3
    # Mutation: avg of whole exp(-C) is not exp(-avg C).
    w=((False,0,(0,0,0,0)),)*2
    C=lambda w: Q(w[0][2][3]%2) if len(w)==1 else ZERO
    PC=average(2,C)
    good=exp_coeff(neg(PC))(w)
    mutated=average(2,exp_coeff(neg(C)))(w)
    assert good==Q(1,4) and mutated==Q(1,2) and good!=mutated
    # Mutation: omit one axis, even with renormalized three-dimensional count.
    omit_axis=[r for r in residues(2) if r[3]==0]
    bad=average(2,C,omit_axis,2**3)
    singleton=w[:1]
    assert bad(singleton)!=bad(shift(singleton,(0,0,0,1)))
    # Mutation: incorrect normalization M^-3 does not fix constants.
    assert average(2,lambda _:ONE,denominator=2**3)(())!=ONE
    # Mutation: discard Koszul signs. Five ingredients here use four odd slots.
    odd=tuple((True,t,(0,0,0,0)) for t in range(4))
    F=lambda w:ONE if w==(odd[1],odd[3]) else ZERO
    G=lambda w:ONE if w==(odd[0],odd[2]) else ZERO
    signed=conv(F,G)(odd)
    unsigned=sum((F(r)*G(k) for _,r,k in splits(odd)),ZERO)
    assert signed==-ONE and unsigned==ONE
    print(f'PASS: {count} exact shifted scalar/source/coboundary checks, independent representative systems and finite correction identity (M=1..4).')
    print('KILLED: averaging full source (1/2 vs 1/4); omitted 4th axis; wrong M^-3 normalization; discarded Koszul signs (-1 vs +1).')

if __name__=='__main__': run()
