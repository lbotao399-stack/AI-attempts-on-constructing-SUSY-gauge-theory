"""Spin and flavor resolved multiplets of local operators. See operator_counts.md.

Run python3 -I -B operator_counts.py --help. The library API also accepts
products, bifundamentals, independent rational charges and abelian factors.
Groups in projected are all projected to their simultaneous singlet. The
last two output labels are twice the two Spin(4) spins.
"""
import argparse
from collections import Counter, defaultdict
from fractions import Fraction
from functools import lru_cache
from itertools import product
from math import lcm, prod
from pathlib import Path
from runpy import run_path

_jets = run_path(str(Path(__file__).with_name("jets.py")))
Simple, Characters = _jets["Simple"], _jets["Characters"]


def _twice(value):
    n = 2*Fraction(value)
    if n < 0 or n.denominator != 1:
        raise ValueError("need a nonnegative integer or half-integer dimension")
    return int(n)


@lru_cache(maxsize=32768)
def _adams(a, b, p):
    """SU(2) irrep a times the Adams operation of degree p on irrep b."""
    if p == 1:
        return tuple((k, 1) for k in range(abs(a-b), a+b+1, 2))
    ans = Counter()
    for w in range(-b, b+1, 2):
        z = a+1+w*p
        if z:
            ans[abs(z)-1] += 1 if z > 0 else -1
    return tuple((k, n) for k, n in ans.items() if n)


@lru_cache(maxsize=8192)
def _spin(a, b, p=1):
    return tuple(((x, y), n*m) for x, n in _adams(a[0], b[0], p)
                 for y, m in _adams(a[1], b[1], p))


def _polynomials(j):
    """Degree-j homogeneous functions on Euclidean four-space."""
    return ((a, a) for a in range(j, -1, -2))


def _jets_at(j, kind, free):
    if kind == "scalar":
        return Counter({(j, j): 1}) if free else Counter(_polynomials(j))
    if kind == "field":
        if free:
            return Counter({(j+2, j): 1, (j, j+2): 1})
        data = Counter()
        for s in _polynomials(j+1):
            data.update(dict(_spin(s, (1, 1))))
        data.subtract(_polynomials(j+2))
    elif kind in ("plus", "minus"):
        plus = kind == "plus"
        if free:
            return Counter({(j+plus, j+(not plus)): 1})
        data = Counter()
        for s in _polynomials(j):
            data.update(dict(_spin(s, (1, 0) if plus else (0, 1))))
    else:
        raise ValueError(kind)
    if any(v < 0 for v in data.values()):
        raise ArithmeticError("negative single-letter multiplicity")
    return +data


def _remove_derivatives(rows, bound):
    # Only for unrestricted jets with no invariant single curvature.
    out = Counter()
    for (n, q, s), m in rows.items():
        if n == 0:
            out[n, q, s] += m
            continue
        for k, spins in enumerate([((0, 0),), ((1, 1),), ((2, 0), (0, 2)),
                                   ((1, 1),), ((0, 0),)]):
            if n+2*k > bound:
                break
            for wedge in spins:
                for target, mult in _spin(s, wedge):
                    out[n+2*k, q, target] += (-1)**k*m*mult
    if any(v < 0 for v in out.values()):
        raise ArithmeticError("negative quotient multiplicity")
    return +out


class Operators:
    """Count normal polynomials, before any source or contact identification.

    projected lists simple factors taken to singlets. For U(1) use one
    conserved charge and select charge zero from the output. Charge entry
    zero is formal R and the others are arbitrary additive symmetries.
    """
    def __init__(self, projected, through=5, *, charges=("R",), free=False):
        self.bound = _twice(through)
        self.groups = tuple(Characters(Simple(g)) for g in projected)
        self.zero = tuple(c.zero for c in self.groups)
        self.charges = tuple(charges)
        if not self.charges or self.charges[0] != "R" or len(set(charges)) != len(charges):
            raise ValueError("use distinct charge names starting with R")
        self.neutral = (0,)*len(charges)
        self.free = free
        self.letters = Counter()
        self.photon = False

    def _letter(self, base, kind, rep, q, copies):
        odd = kind in ("plus", "minus")
        for j in range((self.bound-base)//2+1):
            for spin, mult in _jets_at(j, kind, self.free).items():
                self.letters[base+2*j, odd, rep, q, spin] += copies*mult

    def vector(self, factor=None):
        """One vector multiplet on the selected simple factor or a free U(1)."""
        rep = list(self.zero)
        if factor is None:
            self.photon = True
        elif type(factor) is int and 0 <= factor < len(rep):
            rep[factor] = self.groups[factor].ad
        else:
            raise ValueError("invalid vector factor")
        rep = tuple(rep)
        self._letter(4, "field", rep, self.neutral, 1)
        for sign, kind in ((1, "plus"), (-1, "minus")):
            self._letter(3, kind, rep, (sign, *self.neutral[1:]), 1)
        return self

    def chiral(self, rep, q, copies=1):
        """One chiral representation and its conjugate fields, q on the scalar."""
        if len(rep) != len(self.groups) or len(q) != len(self.charges):
            raise ValueError("one label per projected group and per charge")
        if type(copies) is not int or copies < 1:
            raise ValueError("multiplicity must be a positive integer")
        rep = tuple(tuple(w) for w in rep)
        dual = tuple(c.g.dual_labels(w) for c, w in zip(self.groups, rep, strict=True))
        for sign, w, kind in ((1, rep, "plus"), (-1, dual, "minus")):
            s = tuple(sign*Fraction(x) for x in q)
            self._letter(2, "scalar", w, s, copies)
            self._letter(3, kind, w, (s[0]-sign, *s[1:]), copies)
        return self

    def _multiply(self, left, right, p, exact):
        """Project early when no further letter can fit in the budget."""
        parts = []
        for c, a, b in zip(self.groups, left, right, strict=True):
            if b == c.zero:
                if exact and a != c.zero:
                    return
                parts.append(((a, 1),))
            elif p == 1 and exact:
                if c.g.dual_labels(a) != b:
                    return
                parts.append(((c.zero, 1),))
            else:
                options = c.multiply_adams(a, b, p)
                if exact:
                    options = tuple((v, k) for v, k in options if v == c.zero)
                if not options:
                    return
                parts.append(options)
        for terms in product(*parts):
            yield tuple(v for v, _ in terms), prod(k for _, k in terms)

    def series(self, *, mod_derivatives=False):
        """Return {(weight, charge_tuple, (2j+, 2j-)): irrep multiplicity}."""
        if mod_derivatives and (self.free or self.photon):
            raise ValueError("derivative quotient requires off-shell jets without photons")
        den = lcm(*(Fraction(a).denominator for _, _, _, q, _ in self.letters for a in q))
        powers = [Counter() for _ in range(self.bound+1)]
        least = min((k for k, *_ in self.letters), default=self.bound+1)
        for (k, odd, w, q, spin), copies in self.letters.items():
            for p in range(1, self.bound//k+1):
                dq = tuple(int(a*den)*p for a in q)
                powers[p*k][w, p, dq, spin] += k*copies*(-1 if odd and p % 2 == 0 else 1)
        rows = Counter({(0, self.neutral, (0, 0)): 1})
        levels = [{(self.zero, self.neutral, (0, 0)): 1}]
        cache = {}
        for n in range(1, self.bound+1):
            exact = n+least > self.bound
            out = defaultdict(int)
            for k in range(least, n+1):
                for (rhs, p, dq, ds), a in powers[k].items():
                    for (lhs, q, s), b in levels[n-k].items():
                        key = (lhs, rhs, p, exact)
                        if key not in cache:
                            cache[key] = tuple(self._multiply(*key))
                        if not cache[key]:
                            continue
                        charge = tuple(x+y for x, y in zip(q, dq, strict=True))
                        for rep, value in cache[key]:
                            for spin, mult in _spin(s, ds, p):
                                out[rep, charge, spin] += a*b*value*mult
            level = {}
            for key, v in out.items():
                if v < 0 or v % n:
                    raise ArithmeticError("nonintegral or negative representation multiplicity")
                if not v:
                    continue
                level[key] = v//n
                rep, q, s = key
                if rep == self.zero:
                    rows[n, q, s] = v//n
            levels.append(level)
        if mod_derivatives:
            rows = _remove_derivatives(rows, self.bound)
        return {(Fraction(n, 2), tuple(Fraction(x, den) for x in q), s): m
                for (n, q, s), m in sorted(rows.items())}


def sqcd(colors, flavors, through=4, *, flavor="chiral", free=False):
    """SU(Nc), Nf pairs. Optional projection on SU(f)^2 or enhanced SU(2f)."""
    if type(colors) is not int or type(flavors) is not int or colors < 2 or flavors < 1:
        raise ValueError("need at least two colors, at least one flavor")
    names = [f"A{colors-1}"]
    r = 1-Fraction(colors, flavors)
    fund = (1,)+(0,)*(colors-2)
    if flavor == "enhanced":
        if colors != 2:
            raise ValueError("enhanced flavor option is for SU(2)")
        return Operators(names+[f"A{2*flavors-1}"], through, free=free).vector(0).chiral(
            (fund, (1,)+(0,)*(2*flavors-2)), (r,))
    if flavor not in ("chiral", "none"):
        raise ValueError("flavor must be chiral, enhanced or none")
    chiral = flavor == "chiral" and flavors > 1
    if chiral:
        names.extend([f"A{flavors-1}"]*2)
    op = Operators(names, through, charges=("R", "B"), free=free).vector(0)
    if chiral:
        f = (1,)+(0,)*(flavors-2)
        z = (0,)*(flavors-1)
        op.chiral((fund, f, z), (r, 1))
        op.chiral((fund[::-1], z, f[::-1]), (r, -1))
    else:
        op.chiral((fund,), (r, 1), flavors)
        op.chiral((fund[::-1],), (r, -1), flavors)
    return op


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    model = cli.add_mutually_exclusive_group(required=True)
    model.add_argument("--pure", help="e.g. A1, E8 or A2,G2 for a product")
    model.add_argument("--sqcd", nargs=2, type=int, metavar=("NC", "NF"))
    cli.add_argument("--through", type=Fraction, default=4)
    cli.add_argument("--flavor", choices=("chiral", "enhanced", "none"), default="chiral")
    reduce = cli.add_mutually_exclusive_group()
    reduce.add_argument("--free", action="store_true", help="impose the linear massless equations")
    reduce.add_argument("--mod-derivatives", action="store_true", help="take total derivative quotient")
    cli.add_argument("--neutral", action="store_true", help="select exact zero charges")
    cli.add_argument("--scalars", action="store_true", help="keep only Spin(4) scalars")
    cli.add_argument("--dimensions", action="store_true", help="sum dimensions by weight")
    args = cli.parse_args()
    try:
        if args.pure:
            names = args.pure.split(",")
            op = Operators(names, args.through, free=args.free)
            for i in range(len(names)):
                op.vector(i)
        else:
            op = sqcd(*args.sqcd, args.through, flavor=args.flavor, free=args.free)
        data = op.series(mod_derivatives=args.mod_derivatives)
    except ValueError as exc:
        cli.error(str(exc))
    if not args.dimensions:
        print("weight", *op.charges, "2j+ 2j- multiplicity")
    totals = Counter()
    for (w, q, (a, b)), mult in data.items():
        if args.neutral and any(q) or args.scalars and (a or b):
            continue
        if args.dimensions:
            totals[w] += mult*(a+1)*(b+1)
        else:
            print(w, *q, a, b, mult)
    if args.dimensions:
        print("weight  dimension")
        for w, n in sorted(totals.items()):
            print(w, n)


if __name__ == "__main__":
    main()
