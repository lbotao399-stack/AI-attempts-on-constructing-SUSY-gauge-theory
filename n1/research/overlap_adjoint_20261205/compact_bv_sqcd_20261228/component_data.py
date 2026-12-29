"""Finite local coefficients for component_sum.md on a cubical four-torus.

Cochains use increasing axis tuples in lexicographic order, then the cyclic
coordinates of Gamma. Actions are four integer matrices in this basis.
The CLI takes one cyclic factor, with actions given by multipliers.

    python3 -IB component_data.py 3 --actions -1 1 1 1
    python3 -IB component_data.py 2 --obstruction 1 0 0 0
"""
import argparse
from functools import cache
from itertools import combinations, product
from math import prod

from sympy import Matrix, ZZ, diag, eye, zeros
from sympy.matrices.normalforms import hermite_normal_form, smith_normal_decomp


def tuples(k):
    return list(combinations(range(4), k)) if 0 <= k <= 4 else []


def integral(A):
    return all(v.is_Integer for v in A)


def coboundary(actions, k):
    """Integer lift of (8), also useful on a real torus or a central cover."""
    if len(actions) != 4:
        raise ValueError("four actions required")
    r = actions[0].rows
    cols, rows = tuples(k), tuples(k+1)
    A = zeros(r*len(rows), r*len(cols))
    for u, axis in enumerate(rows):
        for j, i in enumerate(axis):
            v = cols.index(axis[:j]+axis[j+1:])
            A[r*u:r*(u+1), r*v:r*(v+1)] = (-1)**j*(actions[i]-eye(r))
    return A


class TwistedTorus:
    def __init__(self, moduli, actions=None):
        self.moduli = tuple(moduli)
        if any(not isinstance(q, int) or q < 2 for q in self.moduli):
            raise ValueError("integer cyclic orders >= 2 required")
        r = len(self.moduli)
        self.actions = tuple(Matrix(A) for A in (
            [eye(r)]*4 if actions is None else actions))
        if len(self.actions) != 4 or any(A.shape != (r, r) or not integral(A)
                                         for A in self.actions):
            raise ValueError("need four integer actions of the specified size")
        if not r:
            return
        D = diag(*self.moduli)
        for A in self.actions:
            if not integral(D.inv()*A*D):
                raise ValueError("matrix does not respect the cyclic relations")
            if hermite_normal_form(A.row_join(D)).det() != 1:
                raise ValueError("action is not an automorphism")
        for A, B in combinations(self.actions, 2):
            if not integral(D.inv()*(A*B-B*A)):
                raise ValueError("component actions do not commute")

    def orders(self, k):
        return self.moduli*len(tuples(k))

    @cache
    def d(self, k):
        return coboundary(self.actions, k)

    def reduce(self, v, k):
        return tuple(int(x % q) for x, q in zip(v, self.orders(k), strict=True))

    @cache
    def _equations(self, k):
        """Solve A x = y (mod D), and return a lattice basis of all cycles."""
        A = self.d(k)
        r, c = A.shape
        if not r:
            return eye(c), zeros(0, 0), zeros(c, 0)
        D = diag(*self.orders(k+1))
        a, U, V = smith_normal_decomp(A.row_join(-D), domain=ZZ)
        # D is nonsingular. The augmented matrix has full row rank.
        K = V[:c, r:]
        solve = a[:, :r].inv()*U
        return K, solve, V[:c, :r]

    @cache
    def quotient(self, k):
        """Cyclic orders and representative columns of H^k in C^k."""
        if not 0 <= k <= 4:
            raise ValueError("degree outside 0..4")
        n = len(self.orders(k))
        if not n:
            return (), zeros(0, 0)
        K, _, _ = self._equations(k)
        B = self.d(k-1).row_join(diag(*self.orders(k)))
        R = K.inv()*B
        if not integral(R):
            raise ArithmeticError("boundary failed the cycle test")
        a, U, _ = smith_normal_decomp(R, domain=ZZ)
        idx = [i for i in range(n) if abs(a[i, i]) > 1]
        gens = (K*U.inv())[:, idx]
        return tuple(abs(int(a[i, i])) for i in idx), gens

    def affine(self, target, k=2):
        """Return a solution representative of d x=target, or None."""
        q = self.orders(k+1)
        target = tuple(target)
        if not 0 <= k <= 4 or len(target) != len(q) or not integral(Matrix(target)):
            raise ValueError("invalid cochain target or degree")
        if not q:
            return tuple(0 for _ in self.orders(k))
        _, solve, projection = self._equations(k)
        y = solve*Matrix(target)
        if not integral(y):
            return None
        return self.reduce(projection*y, k)

    def classes(self, k=2, target=None):
        """One cochain per class. This enumeration can be large."""
        if target is None:
            target = (0,)*len(self.orders(k+1))
        start = self.affine(target, k)
        if start is None:
            return
        orders, M = self.quotient(k)
        if not orders:
            yield start
            return
        for coef in product(*(range(q) for q in orders)):
            yield self.reduce(Matrix(start)+M*Matrix(coef), k)

    def size(self, k):
        return prod(self.quotient(k)[0])

    def relative_count(self):
        """Multiplicity of (7) divided by that in the trivial component."""
        n, d = prod(self.moduli)**3*self.size(0), self.size(1)
        if n % d:
            raise ArithmeticError("unexpected multiplicity")
        return n//d


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("cyclic", type=int)
    p.add_argument("--actions", type=int, nargs=4, default=[1]*4)
    p.add_argument("--obstruction", type=int, nargs=4, default=[0]*4,
                   help="kappa in triple order 123 124 134 234")
    p.add_argument("--show", type=int, default=0,
                   help="number of representative corrections to print")
    a = p.parse_args()
    C = TwistedTorus((a.cyclic,), [[[x]] for x in a.actions])
    if any(C.reduce(C.d(3)*Matrix(a.obstruction), 4)):
        p.error("obstruction must be a cocycle")
    target = [-x for x in a.obstruction]
    for k in range(5):
        print("H", k, "orders", C.quotient(k)[0], "size", C.size(k))
    print("relative multiplicity per class", C.relative_count())
    if C.affine(target) is None:
        print("obstructed: no corrections")
        return
    print("admissible classes before integration", C.size(2))
    for _, v in zip(range(a.show), C.classes(target=target)):
        print("b", v)


if __name__ == "__main__":
    main()
