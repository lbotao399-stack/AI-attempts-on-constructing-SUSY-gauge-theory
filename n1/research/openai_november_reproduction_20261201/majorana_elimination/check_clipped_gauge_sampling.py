"""Verify periodic box cuts, disturbance of closed paths, and exact kernel Fourier weights."""
from collections import Counter
from itertools import product
import sympy as sp


def bisections(period):
    # All forward links belong to their tail. Check every cut, including the wrap.
    def visit(box):
        lengths = tuple(len(axis) for axis in box)
        longest = max(lengths)
        if longest == 1:
            return 1
        axis = lengths.index(longest)
        left, right = box[axis][:longest//2], box[axis][longest//2:]
        sides = [box[:axis]+(part,)+box[axis+1:] for part in (left,right)]
        sites = set(product(*box))
        half = set(product(*sides[0]))
        seam = set()
        cross = 0
        for site in sites:
            def neighbor(mu):
                out = list(site)
                out[mu] = (out[mu]+1)%period
                return tuple(out)
            end = neighbor(axis)
            if end in sites and (site in half)!=(end in half):
                seam.update((site,end))
            for mu in range(4):
                for nu in range(mu):
                    tails={site,neighbor(mu),neighbor(nu)}
                    if tails<=sites and tails & half and tails-half:
                        cross += 1
        assert len(seam) <= 4*longest**3 and cross <= 6*longest**3
        return sum(visit(side) for side in sides)
    assert visit((tuple(range(period)),)*4) == period**4


def kernel():
    for s in range(2,15):
        square = {j:s-abs(j) for j in range(1-s,s)}
        fourth = Counter()
        for j,a in square.items():
            for l,b in square.items():
                fourth[j+l] += a*b
        assert fourth[0] == (2*s**3+s)//3
        assert sum(fourth.values()) == s**4 and max(fourth) == 2*s-2
        assert all(fourth[j]==fourth[-j] for j in fourth)


def local_trace_ratio():
    # Original time seam and arbitrary exterior hops on a scalar control cycle.
    n = 19
    def gram(update,exterior):
        d = 2*sp.eye(n)
        for j in range(n):
            d[j,(j+1)%n] = -1 if j==n-1 else 1
        d[0,1], d[9,10] = update, exterior
        return d.T*d
    for order in range(1,5):
        deltas=[]
        for exterior in (1,-3):
            old,new = gram(1,exterior),gram(2,exterior)
            assert (new-old).rank()<=2
            deltas.append((new**order-old**order).trace())
        assert deltas[0]==deltas[1] and deltas[0]!=0


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable certificate assertions')
    kernel()
    bisections(5)
    bisections(6)
    local_trace_ratio()
    print('Odd/even box cuts, 13 Jackson kernels and four closed-path differences passed.')
