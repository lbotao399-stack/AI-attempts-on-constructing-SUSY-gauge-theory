"""Exact four-Majorana-coordinate fixtures for the fixed-field subpole comparison.

Run with Python 3 and SymPy 1.14.0. These real rational matrices obey the
charge and chirality identities. They are algebraic fixtures, not lattice
gauge fields, and make no estimate on a gauge integral.
"""
from itertools import combinations

import sympy as sp


def pf(a):
    """Expansion in the first index, with the empty Pfaffian equal to one."""
    if a.rows % 2:
        return 0
    if a.rows == 0:
        return 1
    value = 0
    for j in range(1, a.rows):
        keep = [i for i in range(1, a.rows) if i != j]
        value += (-1) ** (j + 1) * a[0, j] * pf(a.extract(keep, keep))
    return value


def subsets(r):
    for size in range(r + 1):
        yield from combinations(range(r), size)


def wedge(left, right):
    out = {}
    for a, x in left.items():
        for b, y in right.items():
            if set(a).isdisjoint(b):
                key = tuple(sorted(a + b))
                sign = (-1) ** sum(i > j for i in a for j in b)
                out[key] = out.get(key, 0) + sign * x * y
    return out


def coefficients(a, f):
    """Direct Berezin product of pair exponentials; tags left of fine variables."""
    r, n = f.rows, a.rows
    poly = {(): 1}
    for i in range(n):
        for j in range(i + 1, n):
            poly = wedge(poly, {(): 1, (r+i, r+j): -a[i, j]})
    for i in range(r):
        for j in range(n):
            poly = wedge(poly, {(): 1, (i, r+j): f[i, j]})
    fine = tuple(range(r, r + n))
    return {i: (-1) ** (n//2) * poly.get(i + fine, 0) for i in subsets(r)}


def gaussian(s):
    """Coefficients of exp(eta.T s eta / 2)."""
    return {i: pf(s.extract(i, i)) for i in subsets(s.rows)}


def norm_square(poly, t):
    return sum(t**len(i) * x**2 for i, x in poly.items())


def run():
    j = sp.Matrix([[0, 1], [-1, 0]])
    c = sp.diag(j, j)
    gamma = sp.diag(1, 1, -1, -1)
    eye = sp.eye(4)
    good_cases = coeff_contacts = scalar_tests = 0
    for cross in (2, 3):
        x = sp.diag(cross, -cross)
        d = sp.BlockMatrix([[-sp.eye(2)/4, x], [-x, sp.eye(2)]]).as_explicit()
        # D is nonnormal and has a genuinely negative Hermitian direction.
        assert d.T != d and d * d.T != d.T * d
        assert d.T == gamma * d * gamma and (c*d).T == -c*d
        assert (d+d.T)[0, 0] < 0
        f = sp.diag(sp.eye(2)+j, 2*sp.eye(2)-j)
        r = f.T * f
        assert f*c == c*f and f*gamma == gamma*f and d*r != r*d
        raw = coefficients(c*d, f)
        assert raw[()] == pf(c*d) > 0 and pf(c) == 1
        for lam in (sp.Rational(1, 2), sp.Rational(2, 3), sp.Integer(1)):
            shift = eye + lam*d
            dp = d*shift.inv()
            assert dp.inv() == d.inv() + lam*eye
            assert (c*dp).T == -c*dp and (dp+dp.T).is_positive_definite
            assert shift.T*(dp+dp.T)*shift == d+d.T+2*lam*d.T*d
            moved = coefficients(c*dp, f)
            local = gaussian(lam*f*c.inv()*f.T)
            recombined = wedge(moved, local)
            for i, value in raw.items():
                assert pf(c*dp)*value == raw[()]*recombined.get(i, 0)
                coeff_contacts += 1
            assert any(raw[i]*moved[()] != moved[i]*raw[()] for i in raw)
            for t in (sp.Integer(0), sp.Rational(1, 3), sp.Integer(1)):
                probe = t*r
                correction = eye + lam*probe
                restored = d + correction.inv()*probe
                assert (dp+probe)*shift == correction*restored
                # Verify the oriented factorization, not only its determinant square.
                lhs = pf(c*(dp+probe))*raw[()]/moved[()]
                rhs = pf(c*correction)*pf(c*restored)
                assert lhs == rhs and rhs > 0
                assert norm_square(moved, t) <= pf(c*(dp+probe))**2
                # Coefficient triangle for the contact product; keeps all subsets.
                contact_l1 = sum(t**(len(i)//2)*abs(v) for i,v in local.items())
                assert norm_square(raw, t) <= (rhs * contact_l1)**2
                scalar_tests += 1
            good_cases += 1

    # Singular and negative orientations. In the paired diagonal basis the
    # complementary degree-2k comass is the largest product of 2-k pair values
    # in modulus. No inversion is used in either branch.
    bad_contacts = 0
    f = sp.Matrix([[1, 2, 1, 0], [0, 1, 1, 1], [2, 0, 1, -1], [0, 1, 0, 2]])
    for a1,a2 in ((0,-2), (-1,2), (0,0)):
        d = sp.diag(a1,a1,a2,a2)
        p = coefficients(c*d, f)
        assert p[()] == a1*a2
        for i, value in p.items():
            if len(i) % 2:
                assert value == 0
                continue
            k = len(i)//2
            comass = [abs(a1*a2), max(abs(a1), abs(a2)), 1][k]
            rows = f.extract(i, range(4))
            assert value**2 <= comass**2 * (rows*rows.T).det()
            bad_contacts += 1
        if a1 == 0:
            assert p[()] == 0 and p[(0,1,2,3)] == f.det() != 0
    print(f"{good_cases} noncommuting Mobius cases, {coeff_contacts} signed contact coefficients, "
          f"{scalar_tests} oriented probe/norm tests, {bad_contacts} undivided comass tests"
          " including singular saturation: PASS")


if __name__ == "__main__":
    run()
