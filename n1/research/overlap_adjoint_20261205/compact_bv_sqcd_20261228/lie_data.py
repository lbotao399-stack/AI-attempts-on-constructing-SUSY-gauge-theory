"""Exact root, color and center calculations for compact simple factors.

CLI examples:
    python3 -I -B lie_data.py A2 --weight 1 0 --pairs 2
    python3 -I -B lie_data.py E6 --weight 1 0 0 0 0 0 --pairs 3
    python3 -I -B lie_data.py D4 --flux 0 0 0 0 0 1

The flux option takes center-element numbers in the ordered list printed by
this tool (identity is 0), in plane order 12,13,14,23,24,34. For invisible
or incompatible center elements inspect the matter character entry.
"""
import argparse
from collections import deque
from functools import cached_property
from math import lcm
import re
from typing import NamedTuple

import sympy as sp


class Irrep(NamedTuple):
    highest_weight: tuple
    dimension: int
    trace_index: int
    dual: tuple
    reality: str
    center: tuple


def _cartan(name):
    match = re.fullmatch(r"([A-G])([1-9][0-9]*)", name.upper())
    if not match:
        raise ValueError("use a simple type and rank, for example A2, C3 or G2")
    fam, n = match[1], int(match[2])
    valid = (fam == "A" or (fam in "BC" and n >= 2) or (fam == "D" and n >= 4)
             or (fam == "E" and n in (6, 7, 8)) or (fam == "F" and n == 4)
             or (fam == "G" and n == 2))
    if not valid:
        raise ValueError("invalid simple type or rank (use A1 for B1/C1 and A3 for D3)")
    d = [sp.S.One]*n
    a = 2*sp.eye(n)
    for i in range(n-2 if fam in "DE" else n-1):
        a[i, i+1] = a[i+1, i] = -1
    if fam in "DE":
        vertex = n-3 if fam == "D" else 2
        a[vertex, n-1] = a[n-1, vertex] = -1
    if fam == "B":
        d[-1] = sp.S.Half
        a[n-2, n-1] = -2
    if fam == "C":
        d[:-1] = [sp.S.Half]*(n-1)
        a[n-1, n-2] = -2
    if fam == "F":
        d[2:] = [sp.S.Half]*2
        a[1, 2] = -2
    if fam == "G":
        d[0] = sp.Rational(1, 3)
        a[1, 0] = -3
    return sp.ImmutableMatrix(a), tuple(d)


def _mod(v):
    return tuple(x % 1 for x in v)


def _dot(u, v):
    return sum(x*y for x, y in zip(u, v, strict=True))


def _integers(lst, n, *, nonnegative=False):
    if len(lst) != n or any(isinstance(x, bool) or not isinstance(x, (int, sp.Integer))
                            or (nonnegative and x < 0) for x in lst):
        raise ValueError(f"expected exactly {n} integer entries"
                         + (" >= 0" if nonnegative else ""))
    return tuple(map(int, lst))


class Simple:
    """Simple Lie type. Cartan rows are roots and columns are coroots."""

    def __init__(self, name):
        self.name = name.upper()
        self.cartan, self.d = _cartan(name)
        self.rank = len(self.d)
        self._cols = [[int(self.cartan[i, j]) for i in range(self.rank)]
                      for j in range(self.rank)]
        self.k = sp.ImmutableMatrix(sp.diag(*(1/d for d in self.d))*self.cartan)
        self.weight_metric = self.k.inv()
        self._ainv = self.cartan.inv()

    @cached_property
    def positive_roots(self):
        r = range(self.rank)
        seen = set()
        todo = [tuple(int(i == j) for j in r) for i in r]
        while todo:
            root = todo.pop()
            if root in seen:
                continue
            seen.add(root)
            for j in r:
                diff = _dot(root, self._cols[j])
                if diff:
                    new = list(root)
                    new[j] -= diff
                    if new[j] >= 0:
                        todo.append(tuple(new))
        return tuple(sorted(seen, key=lambda m: (sum(m), m)))

    @property
    def dim(self):
        return self.rank+2*len(self.positive_roots)

    @cached_property
    def hdual(self):
        col = self._cols[0]
        value = sum(_dot(m, col)**2 for m in self.positive_roots)/self.k[0, 0]
        if not value.is_Integer:
            raise ArithmeticError("adjoint root sum did not give an integer")
        return int(value)

    @cached_property
    def center(self):
        """Center elements in coroot coordinates modulo the unit lattice."""
        origin = (sp.S.Zero,)*self.rank
        generators = [_mod(self._ainv.col(i)) for i in range(self.rank)]
        pending = deque([origin])
        seen = {origin}
        result = []
        while pending:
            x = pending.popleft()
            result.append(x)
            for gen in generators:
                y = _mod(u+v for u, v in zip(x, gen))
                if y not in seen:
                    seen.add(y)
                    pending.append(y)
        if len(result) != self.cartan.det():
            raise ArithmeticError("wrong coweight quotient size")
        return tuple(result)

    def lift(self, coweight_labels):
        """A lift in simple coroot coordinates, no mod 1 reduction."""
        u = _integers(coweight_labels, self.rank)
        return tuple(self._ainv*sp.Matrix(u))

    def order(self, idx):
        return lcm(*(int(t.q) for t in self._get(idx)))

    def _get(self, idx):
        if not isinstance(idx, int) or isinstance(idx, bool) or not 0 <= idx < len(self.center):
            raise ValueError(f"center index must be between 0 and {len(self.center)-1}")
        return self.center[idx]

    @cached_property
    def _pair_table(self):
        c = sp.Matrix(self.center)
        return tuple(tuple(x % 1 for x in row) for row in (c*self.k*c.T).tolist())

    def pairing(self, i, j):
        self._get(i)
        self._get(j)
        return self._pair_table[i][j]

    def surviving_power(self, subgroup_generators=None):
        idx = tuple(range(len(self.center)) if subgroup_generators is None else subgroup_generators)
        return lcm(*(int(self.pairing(i, j).q) for i in idx for j in idx))

    def fraction(self, flux):
        """P(beta) in [0,1). The adjoint phase in turns is -P(beta)."""
        m = _integers(flux, 6)
        return (self.pairing(m[0], m[5])-self.pairing(m[1], m[4])
                + self.pairing(m[2], m[3])) % 1

    def adjoint_residue(self, flux):
        modulus = 2*self.hdual
        ans = (-modulus*self.fraction(flux)) % modulus
        if not ans.is_Integer:
            raise ArithmeticError("non-integral adjoint index")
        return int(ans)

    def dual_labels(self, highest):
        """Move minus the highest weight to the dominant chamber."""
        y = list(-i for i in _integers(highest, self.rank, nonnegative=True))
        for _ in range(len(self.positive_roots)+1):
            j = next((i for i, x in enumerate(y) if x < 0), None)
            if j is None:
                return tuple(y)
            val = y[j]
            y = [x-val*self._cols[k][j] for k, x in enumerate(y)]
        raise ArithmeticError("chamber reduction did not terminate")

    def irrep(self, highest):
        m = _integers(highest, self.rank, nonnegative=True)
        dim = sp.S.One
        for root in self.positive_roots:
            positive = [t*d for t, d in zip(root, self.d)]
            dim *= 1+_dot(positive, m)/sum(positive)
        casimir = _dot(m, self.weight_metric*sp.Matrix([x+2 for x in m]))
        trace = dim*casimir/self.dim
        if not dim.is_Integer or not trace.is_Integer:
            raise ArithmeticError("non-integral dimension or trace index")
        dual = self.dual_labels(m)
        phases = tuple(_dot(m, c) % 1 for c in self.center)
        if dual == m:
            parity = _dot(m, self._ainv*sp.ones(self.rank, 1)) % 1
            if parity not in (sp.S.Zero, sp.S.Half):
                raise ArithmeticError("inconsistent self-duality")
            reality = "real" if not parity else "quaternionic"
        else:
            reality = "complex"
        return Irrep(m, int(dim), int(trace), dual, reality, phases)

    def matter(self, highest, copies, *, paired=True):
        """Trace data for copies of the irrep, paired or of real type.

        The charge is the common one at vanishing superpotential. A neutral
        block cannot cancel the gluino anomaly. No coupling evolution is run.
        """
        if not isinstance(copies, int) or isinstance(copies, bool) or copies < 1:
            raise ValueError("copies must be positive")
        rep = self.irrep(highest)
        if not paired and rep.reality != "real":
            raise ValueError("an unpaired matter block in this construction must be of real type")
        count = (2 if paired else 1)*copies
        index = count*rep.trace_index
        charge = 1-sp.Rational(2*self.hdual, index) if index else None
        return {"real_color_dimension": count*rep.dimension, "matter_trace_index": index,
                "common_squark_R": charge, "one_loop_b0": 3*self.hdual-sp.Rational(index, 2),
                "allowed_center": tuple(i for i, phase in enumerate(rep.center) if not phase)}


def _show(args):
    g = Simple(args.type)
    print(f"{g.name}    dim={g.dim}    h^vee={g.hdual}    adjoint index factor={2*g.hdual}")
    print("Cartan matrix (roots by coroots)")
    for row in g.cartan.tolist():
        print("   ", *row)
    print("Center elements   order   lift in simple coroot coordinates modulo 1")
    for i, z in enumerate(g.center):
        print(f"  {i:>4}             {g.order(i):>4}   {z}")
    print("Full-center surviving power =", g.surviving_power())
    if args.flux is not None:
        frac = g.fraction(args.flux)
        print(f"Flux pairing={frac}    phase in turns={(-frac) % 1}    "
              f"adjoint index={g.adjoint_residue(args.flux)} mod {2*g.hdual}")
    if args.weight is not None:
        rep = g.irrep(args.weight)
        print(f"Representation dim={rep.dimension}    trace index={rep.trace_index}    {rep.reality}")
        print(f"Dual={rep.dual}    center character in turns={rep.center}")
        if args.flux and any(rep.center[x] for x in args.flux):
            print("This representation does not descend through the specified color flux.")
        if args.pairs is not None or args.real is not None:
            paired = args.real is None
            answer = g.matter(args.weight, args.pairs if paired else args.real, paired=paired)
            for name, value in answer.items():
                print(name, "=", value if value is not None else "no cancellation")
            print("Trace test only. Verify the gauge collar and any superpotential separately.")
    elif args.pairs is not None or args.real is not None:
        raise ValueError("supply --weight to use a matter multiplicity")


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("type", help="A1, A2, B3, C2, D4, E6, E7, E8, F4, G2, ...")
    parser.add_argument("--weight", nargs="+", type=int, help="Dynkin labels")
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--pairs", type=int, help="number of vectorlike pairs")
    group.add_argument("--real", type=int, help="number of real matter chirals")
    parser.add_argument("--flux", nargs=6, type=int, help="six indices into the printed center list")
    args = parser.parse_args()
    try:
        _show(args)
    except ValueError as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    main()
