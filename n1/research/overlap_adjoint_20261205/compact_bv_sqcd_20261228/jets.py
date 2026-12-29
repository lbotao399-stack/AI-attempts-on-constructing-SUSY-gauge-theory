"""Exact local gauge-singlet counts on simple algebras.

See jets.md. Ordinary (positive) counts, with exterior statistics on
fermionic jet coordinates. No equations of motion or integration by parts.
All Lie algebra weights below are Dynkin labels, using rows for roots.
"""
import argparse
from collections import Counter, deque, defaultdict
from fractions import Fraction
from math import comb, lcm
from pathlib import Path
from runpy import run_path

Simple = run_path(str(Path(__file__).with_name("lie_data.py")))["Simple"]


def _add(x, y, k=1):
    return tuple(i+k*j for i, j in zip(x, y, strict=True))


def _dot(x, y):
    return sum(i*j for i, j in zip(x, y, strict=True))


class Characters:
    """Weyl numerator arithmetic with root strings and signed dominant folding."""
    def __init__(self, algebra):
        self.g = algebra
        r = algebra.rank
        self.zero = (0,)*r
        self.rows = [tuple(int(x) for x in algebra.cartan.row(i)) for i in range(r)]
        self.positive = [tuple(sum(m[i]*self.rows[i][j] for i in range(r))
                               for j in range(r)) for m in algebra.positive_roots]
        self.ad = self.positive[-1]
        adj = Counter({self.zero: r})
        for root in self.positive:
            adj[root] += 1
            adj[tuple(-i for i in root)] += 1
        self._weights = {self.ad: adj, self.zero: Counter({self.zero: 1})}
        self._cache = {}
        self._fold_cache = {}

    def weights(self, highest):
        """Full character by Freudenthal recursion, with dimension check."""
        top = tuple(highest)
        if top in self._weights:
            return self._weights[top].copy()
        rep = self.g.irrep(top)
        top = rep.highest_weight
        todo = deque([top])
        lower = {top: self.zero}
        while todo:
            w = todo.popleft()
            for i, k in enumerate(w):
                for step in range(1, k+1):
                    v = _add(w, self.rows[i], -step)
                    if v not in lower:
                        levels = list(lower[w])
                        levels[i] += step
                        lower[v] = tuple(levels)
                        todo.append(v)
        scale = lcm(*(int(x.q) for x in self.g.d))
        unit = tuple(int(x*scale) for x in self.g.d)
        metrics = [tuple(i*j for i, j in zip(m, unit)) for m in self.g.positive_roots]
        mult = Counter({top: 1})
        for w in sorted(lower, key=lambda v: sum(lower[v])):
            if w == top:
                continue
            gap = sum(n*d*(a+b+2) for n, d, a, b in zip(lower[w], unit, top, w))
            numerator = 0
            for alpha, metric in zip(self.positive, metrics):
                v = _add(w, alpha)
                while v in mult:
                    numerator += 2*_dot(metric, v)*mult[v]
                    v = _add(v, alpha)
            if gap <= 0 or numerator <= 0 or numerator % gap:
                raise ArithmeticError("invalid Freudenthal multiplicity")
            mult[w] = numerator//gap
        if sum(mult.values()) != rep.dimension:
            raise ArithmeticError("weight multiplicity sum failed")
        self._weights[top] = mult
        return mult.copy()

    def fold(self, shifted):
        """Return sign and dominant highest weight, or sign zero on a wall."""
        key = shifted
        if key in self._fold_cache:
            return self._fold_cache[key]
        sign = 1
        for _ in range(len(self.positive)+1):
            if 0 in shifted:
                ans = 0, self.zero
                break
            negative = next((i for i, v in enumerate(shifted) if v < 0), None)
            if negative is None:
                ans = sign, tuple(v-1 for v in shifted)
                break
            shifted = _add(shifted, self.rows[negative], -shifted[negative])
            sign = -sign
        else:
            raise ArithmeticError("dominant folding failed")
        self._fold_cache[key] = ans
        return ans

    def multiply_adams(self, highest, other, power):
        """Irreducible coefficients of chi_highest times psi^power(chi_other)."""
        if type(power) is not int or power < 1:
            raise ValueError("Adams power must be a positive integer")
        key = (tuple(highest), tuple(other), power)
        if key not in self._cache:
            shifted = tuple(x+1 for x in highest)
            out = Counter()
            for mu, mult in self.weights(other).items():
                sign, weight = self.fold(_add(shifted, mu, power))
                out[weight] += sign*mult
            self._cache[key] = tuple((w, n) for w, n in out.items() if n)
        return self._cache[key]


def _types(c, bound, matter, copies, paired, holomorphic):
    """Yield (twice engineering dimension, multiplicity, odd, highest, R, baryon)."""
    h = c.g.hdual
    if not holomorphic:
        for i in range(bound//2+1):
            if 4+2*i <= bound:
                curvature = 4*comb(i+4, 3)-comb(i+5, 3)
                yield 4+2*i, curvature, False, c.ad, 0, 0
            if 3+2*i <= bound:
                for sign in (-1, 1):
                    yield 3+2*i, 2*comb(i+3, 3), True, c.ad, sign, 0
    if matter is None:
        return
    info = c.g.matter(matter, copies, paired=paired)
    index = info["matter_trace_index"]
    if not index:
        raise ValueError("use a nontrivial matter representation for the common charge")
    r = 1-Fraction(2*h, index)
    rep = c.g.irrep(matter)
    blocks = [(rep.highest_weight, 1), (rep.dual, -1)] if paired else [(rep.highest_weight, 0)]
    for top, b in blocks:
        if holomorphic:
            yield 2, copies, False, top, r, b
            continue
        dual = c.g.dual_labels(top)
        for sign, w in ((1, top), (-1, dual)):
            for i in range(bound//2+1):
                n = copies*comb(i+3, 3)
                if 2+2*i <= bound:
                    yield 2+2*i, n, False, w, sign*r, sign*b
                if 3+2*i <= bound:
                    yield 3+2*i, 2*n, True, w, sign*(r-1), sign*b


def counts(algebra, through=5, matter=None, copies=1, *, paired=True,
           holomorphic=False, refine=True):
    """Map (dimension, formal R charge, baryon number) to singlet multiplicity.

    through can be an integer or exact half-integer. In holomorphic mode
    only undifferentiated chiral scalar variables are used. With refine=False
    both charges are set to zero. This can greatly reduce time and memory.
    """
    bound = Fraction(through)*2
    if bound < 0 or bound.denominator != 1:
        raise ValueError("expected nonnegative integral or half-integral weight")
    bound = int(bound)
    if holomorphic and matter is None:
        raise ValueError("holomorphic mode requires matter")
    c = Characters(Simple(algebra) if isinstance(algebra, str) else algebra)
    types = list(_types(c, bound, matter, copies, paired, holomorphic))
    den = lcm(*(Fraction(q).denominator for _, _, _, _, q, _ in types))
    terms = [Counter() for _ in range(bound+1)]
    for k, num, odd, w, r, baryon in types:
        for p in range(1, bound//k+1):
            charges = (int(den*r)*p, p*baryon) if refine else (0, 0)
            terms[k*p][w, p, *charges] += k*num*(-1 if odd and p % 2 == 0 else 1)
    # n H_n = sum_{k p <= n} k m_k (-1)^((p+1) parity)
    #                         psi^p(chi_k) H_{n-kp}.
    levels = [Counter({(c.zero, 0, 0): 1})]
    result = {(Fraction(0), Fraction(0), 0): 1}
    for n in range(1, bound+1):
        total = defaultdict(int)
        for degree in range(1, n+1):
            if not terms[degree]:
                continue
            prev = levels[n-degree]
            for (w, p, dq, db), coef in terms[degree].items():
                for (v, q, b), mult in prev.items():
                    for target, val in c.multiply_adams(v, w, p):
                        total[target, q+dq, b+db] += val*coef*mult
        level = {}
        for k, val in total.items():
            if val < 0 or val % n:
                raise ArithmeticError("nonintegral or negative character in jet series")
            if val:
                level[k] = val//n
                w, q, b = k
                if w == c.zero:
                    result[Fraction(n, 2), Fraction(q, den), b] = val//n
        levels.append(level)
    return dict(sorted(result.items()))


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("algebra", help="A2 for SU(3), E6, G2, etc.")
    cli.add_argument("--through", type=Fraction, default=5)
    cli.add_argument("--weight", nargs="+", type=int, help="matter Dynkin labels")
    multiplicity = cli.add_mutually_exclusive_group()
    multiplicity.add_argument("--pairs", type=int)
    multiplicity.add_argument("--real", type=int)
    cli.add_argument("--holomorphic", action="store_true")
    cli.add_argument("--unrefined", action="store_true")
    args = cli.parse_args()
    if args.weight is None and (args.real is not None or args.pairs is not None):
        cli.error("supply --weight with a multiplicity")
    number = args.real if args.real is not None else args.pairs
    try:
        data = counts(args.algebra, args.through, args.weight, 1 if number is None else number,
                      paired=args.real is None, holomorphic=args.holomorphic, refine=not args.unrefined)
    except ValueError as exc:
        cli.error(str(exc))
    print("dimension   count" if args.unrefined else "dimension   R     baryon   count")
    for (w, r, b), count in data.items():
        print(f"{str(w):>7} {count:>10}" if args.unrefined else
              f"{str(w):>7}  {str(r):>5} {b:>8} {count:>8}")


if __name__ == "__main__":
    main()
