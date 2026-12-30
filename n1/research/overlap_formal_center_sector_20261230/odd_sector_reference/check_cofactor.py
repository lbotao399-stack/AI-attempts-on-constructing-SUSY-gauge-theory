"""Exact algebraic checks. None assumes a finite fixture represents a gauge integral."""
from collections import Counter
from functools import lru_cache
from itertools import product
from math import prod
import json
import sympy as s


def pf(a):
    """Skew top coefficient in the displayed coordinate order."""
    assert a == -a.T

    @lru_cache(None)
    def sub(indices):
        if not indices:
            return s.S.One
        i, *tail = indices
        return sum((-1)**j*a[i, k]*sub(tuple(t for t in tail if t != k))
                   for j, k in enumerate(tail) if a[i, k] != 0)
    return s.expand(sub(tuple(range(a.rows))))


def occupied():
    # Four lines of each chirality. One real mixed pair uses c=3/5.
    j = s.Matrix([[0, 1], [-1, 0]])
    g = s.diag(*([1]*8 + [-1]*8))
    charge = -s.diag(*(8*[j]))*g
    assert pf(charge) == 1
    m, x, y, z, w = s.symbols("m x y z w", real=True)
    c, t = s.Rational(3, 5), s.Rational(4, 5)
    eye = s.eye(16)
    checks = 0
    for sigma, slots in product([1, -1], [1, 3]):
        # slots=3 tests saturation with an extra pair of opposite mismatches
        # and unchanged signed index. There is no claim about its gauge frequency.
        off = 0 if sigma == 1 else 8
        p = s.diag(*([1]*8 + [0]*8))
        p[off:off+2, off:off+2] = ((1-sigma)//2)*s.eye(2)
        if slots == 3:
            p[4:6, 4:6] = s.zeros(2)
            p[12:14, 12:14] = s.eye(2)
        pair = c*eye[:, 6:8]+t*eye[:, 14:16]
        p[6:8, 6:8] = s.zeros(2)
        p += pair*pair.T
        # Rotate the mismatch across two lines, mixing both spin partners.
        a = s.eye(16)
        a[off:off+4, off:off+4] = (c*s.eye(2)).row_join(t*j).col_join(
            (t*j).row_join(c*s.eye(2)))
        assert a.T*a == eye and a.T*charge*a == charge
        p = a*p*a.T
        assert p*p == p and p == p.T and p.trace() == 8-2*sigma
        d = (eye+g*(2*p-eye))/2
        assert d.rank() == 16-2*slots
        bare = charge*d
        poly = pf(charge*(d+m*(eye-d)))
        assert s.expand(poly - m**slots*(c*c + m*m*t*t)) == 0
        c1 = poly.coeff(m, 1)
        assert c1 == (c*c if slots == 1 else 0)
        # The degree-two contact is zero because the empty coefficient vanishes.
        # Read the ordered row pair by a bordered Pfaffian independently.
        for sign in [1, -1]:
            r = s.zeros(2, 16)
            i = 0 if sign == 1 else 8
            r[:, i:i+8] = s.kronecker_product(s.Matrix([[x, y, z, w]]), s.eye(2))
            b = s.zeros(2).row_join(r).col_join((-r.T).row_join(bare))
            coeff = sign*pf(b)
            expect = c1*(c*c*x*x+t*t*y*y) if sign == sigma else 0
            assert s.expand(coeff-expect) == 0
            assert coeff.subs({x: 0, y: 0}) == 0
            checks += 1
    return checks


def smooth():
    # The neutral component of a Cartan connection carries only the AP signs.
    # Check the four-dimensional smooth box on an exact tensor-product input.
    L, n = 3, 32
    N = L*n
    counts = Counter(sum(d) for d in product(range(-1, 2), repeat=4))
    sample = sum(counts.values())
    assert sample == L**4
    assert all(sum(a for r, a in counts.items() if r % L == b) == L**3 for b in range(L))
    total, passed, wrong = [], [], []
    for axis in range(4):
        f = [((k+1)*(axis+2)) % 13 - 3 for k in range(N)]
        appear = Counter()
        sums, unseamed = [], []
        for y in range(n):
            value, invalid = 0, 0
            for r, mult in counts.items():
                wrap, pos = divmod(y*L+r, N)
                appear[pos] += mult
                value += (-1 if wrap % 2 else 1)*mult*f[pos]
                invalid += mult*f[pos]
            sums.append(value)
            unseamed.append(invalid)
        assert set(appear.values()) == {L**3} and len(appear) == N
        total.append(sum(v*v for v in f))
        passed.append(sum(v*v for v in sums))
        wrong.append(sum(v*v for v in unseamed))
    weight = sample**4
    norm = s.Rational(L**3*prod(passed), weight**2)
    wrong_norm = s.Rational(L**3*prod(wrong), weight**2)
    fine = prod(total)
    assert 0 < norm < fine/s.Integer(L)
    assert wrong_norm != norm
    # Tensorized second moments of the raw per-root samples.
    spread = s.Integer(weight)*(weight//L**4)*fine - prod(passed)
    assert s.Rational(fine, L)-norm == L**3*spread/weight**2
    return str(norm/fine)


def tilted():
    # Paired lines under a transverse graph shift. The adjoint action
    # restores the displaced volume even for many occupied columns.
    r, t = s.symbols("r t", real=True)
    c = (1-r*r)/(1+r*r)
    q = 2*r/(1+r*r)
    b = s.Matrix([c, q]) + t*s.Matrix([-q, c])
    assert s.cancel((b.T*b)[0]-(1+t*t)) == 0
    d = b*b.T/(1+t*t)
    assert (d*d-d).applyfunc(s.cancel) == s.zeros(2)
    y = b[1]/b[0]
    assert s.cancel((1+t*t)/(1+y*y)-b[0]**2) == 0
    assert s.cancel(y*y - (1/d[0, 0]-1)) == 0
    assert s.cancel(y*y - (1/(1-d[1, 1])-1)) == 0


def budgets():
    pairs = 0
    for k, q in product(range(25), repeat=2):
        d = 2*(k+q)
        for scalar in range(0, d+1, 4):
            active = d-scalar
            if (2+2*k-2*q) % 4 == 0:
                assert active >= 2 and active % 4 == 2
                pairs += 1
    # Use the large-L choice without fractional-power rounding.
    L, n0, stop = 3**10, 32*3, 3
    lam = 3
    for J in range(stop+1, 18):
        a_inv = n0*L**J
        r = J-stop
        rad = a_inv//(3**5*lam)**r
        assert rad == n0*(3**4)**J*(3**6)**stop
        assert s.Rational(a_inv**4, L**(4*r)*rad**4) == s.Rational(lam**4, L**2)**r
        assert s.Rational(1, rad**2*L**r) == s.Rational(lam**(2*r), a_inv**2)
    return pairs


if __name__ == "__main__":
    tilted()
    print(json.dumps(dict(pair_tests=occupied(), neutral_ratio=smooth(), tilted=True,
                          residue_splits=budgets()), sort_keys=True, separators=(",", ":")))
