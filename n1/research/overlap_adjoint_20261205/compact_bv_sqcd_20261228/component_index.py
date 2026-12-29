"""Twisted adjoint residues in component_index.md. See also lie_data.py.

For one Lie type, copies in their given order, each of the four generators
permutes the concatenated list of simple coroots. An action written
(2,1,0) takes a column (x,y,z) to (z,y,x). Indices start at zero.
Each of the six planes gets one center number per copy, in lie_data order.

    python3 -IB component_index.py A3 --actions 2,1,0 - - - --flux 1 0 0 0 0 2
    python3 -IB component_index.py A1 --copies 2 --actions 1,0 - - - --flux 1,0 0,0 0,0 0,0 0,0 1,1
"""
import argparse
from functools import cached_property
from pathlib import Path
from runpy import run_path
from typing import NamedTuple

from sympy import Matrix, Rational, ZZ, diag, eye, zeros
from sympy.matrices.normalforms import smith_normal_decomp

ROOT = Path(__file__).resolve().parent
Simple = run_path(str(ROOT/"lie_data.py"))["Simple"]
coboundary = run_path(str(ROOT/"component_data.py"))["coboundary"]


class Residue(NamedTuple):
    orbit: tuple
    fraction: Rational
    index: int
    modulus: int


def orbits(actions):
    remaining = set(range(len(actions[0])))
    while remaining:
        todo = [min(remaining)]
        seen = set()
        while todo:
            i = todo.pop()
            if i in seen:
                continue
            seen.add(i)
            todo.extend(A[i] for A in actions)
        remaining -= seen
        yield tuple(sorted(seen))


def rows(axes, count):
    return [count*k+i for k in range(6) for i in axes]


def correction(actions):
    """For a permutation lattice, split the degree-two differential on its image."""
    n = len(actions[0])
    ds = [eye(n)[list(A), :] for A in actions]
    d = coboundary(ds, 2)
    if d.is_zero_matrix:
        return d, zeros(6*n, 4*n)
    D, U, V = smith_normal_decomp(d, domain=ZZ)
    if any(abs(v) > 1 for v in D.diagonal()):
        raise ArithmeticError("unexpected torsion in degree three")
    B = V*D.T*U
    if d*B*d != d:
        raise ArithmeticError("differential splitting failed")
    return d, B


class TwistedIndex:
    def __init__(self, name, copies=1, actions=None):
        self.s = Simple(name)
        r = self.s.rank
        if type(copies) is not int or copies < 1:
            raise ValueError("need at least one simple factor")
        self.copies = copies
        self.size = n = r*copies
        ident = tuple(range(n))
        if actions is None:
            actions = [ident]*4
        self.actions = a = tuple(ident if p is None else tuple(p) for p in actions)
        if len(a) != 4:
            raise ValueError("expected four actions")
        K = diag(*([self.s.cartan]*copies))
        for p in a:
            if any(type(i) is not int for i in p) or tuple(sorted(p)) != ident:
                raise ValueError("permutation expected")
            if K.extract(p, p) != K:
                raise ValueError("action is not an automorphism of the Dynkin diagram")
        for p in a:
            for q in a:
                if any(q[p[i]] != p[q[i]] for i in ident):
                    raise ValueError("actions do not commute")
        self.blocks = tuple(orbits(tuple(tuple(p[i]//r for i in range(0, n, r))
                                         for p in a)))

    @cached_property
    def _decomposition(self):
        result = []
        for O in orbits(self.actions):
            acts = [tuple(O.index(p[j]) for j in O) for p in self.actions]
            result.append((O, *correction(acts)))
        return result

    def raw(self, flux):
        """One-cell lifts in coroot coordinates as a single column."""
        f = [tuple(plane) for plane in flux]
        if len(f) != 6 or any(len(x) != self.copies for x in f):
            raise ValueError("need one center label per copy in each of six planes")
        return Matrix([w for plane in f for i in plane for w in self.s._get(i)])

    def lift(self, flux):
        """Integral coweight lift with d(lambda) exactly zero."""
        raw = self.raw(flux)
        lifted = zeros(6*self.size, 1)
        for O, d, B in self._decomposition:
            ids = rows(O, self.size)
            x = raw[ids, :]
            y = d*x
            if not all(t.is_Integer for t in y):
                raise ValueError("flux is not closed as a twisted center cochain")
            v = x-B*y
            if not (d*v).is_zero_matrix:
                raise ArithmeticError("could not close the lift")
            for i, z in zip(ids, v, strict=True):
                lifted[i] = z
        return lifted.reshape(6, self.size)

    def harmonic(self, flux):
        """Apply the invariant projection to the closed lift, plane by plane."""
        y = self.lift(flux)
        for O, _, _ in self._decomposition:
            avg = y[:, list(O)]*Matrix([Rational(1, len(O))]*len(O))
            for i in O:
                y[:, i] = avg
        return y

    def residues(self, flux):
        v = self.harmonic(flux)
        r, m = self.s.rank, 2*self.s.hdual
        result = []
        for O in self.blocks:
            p = 0
            for j in O:
                Y = v[:, r*j:r*(j+1)]
                k = Y*self.s.k*Y.T
                p += k[0, 5]-k[1, 4]+k[2, 3]
            p = p % 1
            index = (-m*p) % m
            if not index.is_Integer or int(index) % 2:
                raise ArithmeticError("unexpected adjoint residue")
            result.append(Residue(O, p, int(index), m))
        return tuple(result)


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("name")
    cli.add_argument("--copies", type=int, default=1)
    cli.add_argument("--actions", nargs=4, default=["-"]*4)
    cli.add_argument("--flux", nargs=6, required=True)
    args = cli.parse_args()
    def parse(x):
        return tuple(map(int, x.split(",")))
    try:
        idx = TwistedIndex(args.name, args.copies,
                           [None if a == "-" else parse(a) for a in args.actions])
        flux = list(map(parse, args.flux))
        out = idx.residues(flux)
    except ValueError as e:
        cli.error(str(e))
    print("harmonic lift in simple coroot coordinates")
    for row in idx.harmonic(flux).tolist():
        print("  ", *row)
    for item in out:
        print(item)


if __name__ == "__main__":
    main()
