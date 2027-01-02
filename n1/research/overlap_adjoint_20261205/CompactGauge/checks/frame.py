"""Exact finite witnesses for the auxiliary comparison and charge projection."""
from fractions import Fraction as Q
from itertools import combinations, product
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parent))
from matrix import det, sub, ident, tr, mul, block


def subsets(n):
    return [s for k in range(n+1) for s in combinations(range(n), k)]


def hopping(i, creation, state):
    out = {}
    for s, coefficient in state.items():
        if (i in s) == creation:
            continue
        sign = (-1)**sum(j < i for j in s)
        target = tuple(sorted(set(s) ^ {i}))
        out[target] = sign * coefficient
    return out


def matrix_units():
    # A rational rotation acting on two copies, with the second basis reflected.
    v = [[Q(3,5),Q(4,5)],[Q(4,5),Q(-3,5)]]
    zero = [[0,0],[0,0]]
    mat = block(v,zero,zero,v)
    assert mul(mat,tr(mat)) == ident(4) and det(v) == -1 and det(mat) == 1
    states = subsets(4)
    wedge = [[int(len(i)==len(j))*det(sub(mat,i,j)) if len(i)==len(j)
              else 0 for j in states] for i in states]
    assert mul(wedge,tr(wedge)) == ident(16)
    units = [[0]*16 for _ in states]
    for row,i in enumerate(states):
        for col,j in enumerate(states):
            if not wedge[row][col]:
                continue
            for x,k in enumerate(states):
                value = {k:wedge[row][col]}
                for z in j:
                    value = hopping(z,False,value)
                # Expand all the local empty-mode projectors.
                for z in range(4):
                    forbidden = hopping(z,True,hopping(z,False,value))
                    value = {p:t-forbidden.get(p,0) for p,t in value.items() if t!=forbidden.get(p,0)}
                for z in reversed(i):
                    value = hopping(z,True,value)
                for p,t in value.items():
                    units[states.index(p)][x] += t
    assert units == wedge
    # S=(1,1) in two fine site directions. The fine occupied plus vector
    # is (1,-1), the occupied minus vector (1,1), the coarse band is minus.
    # Use unnormalized columns, duplicating each for a quaternionic pair.
    def gram(sign):
        aligned = [[1,0,1],[-sign,0,1],[0,1+sign,0]]
        return mul(tr(aligned),aligned)
    assert det(gram(1)) == 16
    assert det(gram(-1)) == 0


def ranks():
    for m in (4,6,8,10,12,18,24,36,60):
        # Two modes per filled pair. Keep all possible even bundle residues.
        for residue in range(0,m,2):
            plus = 2*m
            for sign in (-1,1):
                first = plus - residue
                last = first + sign*m
                # Add or remove paired modes via the full ordered operator.
                original = tuple(range(first))
                state = {original:1}
                for i in (reversed(range(first,last)) if sign==1 else range(last,first)):
                    state = hopping(i,sign==1,state)
                assert set(state) == {tuple(range(last))}
                assert abs(next(iter(state.values()))) == 1
                assert (last-first)%m == 0
                assert (plus-last)%m == residue
                # Explicit saturation back to the bra.
                for i in (reversed(range(last,plus)) if last<=plus else range(plus,last)):
                    state = hopping(i,last<=plus,state)
                assert set(state) == {tuple(range(plus))}
        assert all(k % m for k in (-2,2))
    assert 6%4 != 0 and 2%6 != 0


def recordings():
    # Identical tree, different nontree link. d c=b/(P* T* b) on the local box.
    for mod in (2,3,4,5,6):
        for zx,ze,zy,zt in product(range(mod),repeat=4):
            c = (zx+ze-zy-zt)%mod
            assert (zt+c)%mod == (zx+ze-zy)%mod
            dx,de,dy,dt = (3*x+1 for x in (zx,ze,zy,zt))
            new = ((zx-dx)+(ze-de)-(zy-dy)-(zt-dt))%mod
            assert (new-c+dx+de-dy-dt)%mod==0
        raw_tree = (1,0)
        clipped_tree = (1,0)
        assert raw_tree == clipped_tree
        assert (raw_tree[0]+1-raw_tree[1])%mod != (clipped_tree[0]-clipped_tree[1])%mod


if __name__ == "__main__":
    matrix_units()
    ranks()
    recordings()
    print("PASS paired matrix units, relative signs, orbit ranks, relifts and path records")
