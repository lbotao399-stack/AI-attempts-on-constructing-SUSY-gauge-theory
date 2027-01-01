"""Cut, sign and independent-basis checks for second-arrow.md."""
from fractions import Fraction as Q
from itertools import product
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parent))
from test_np_translation_square import hits, combine


def table():
    for n, wt, ch, lines in (
        (11, 9, 2, set()), (12, 11, 3, set()),
        (11, 10, 3, set()), (12, 12, 0, set()),
        (12, 8, 0, {"Z"}), (13, 10, 1, set()), (14, 12, 2, {"C6"}),
        (12, 9, 1, set()), (13, 11, 2, set()), (14, 9, 3, {"U"}),
        (16, 12, 0, {"Z6"}),
    ):
        assert hits(n, wt, ch) == lines, (n, wt, ch, hits(n, wt, ch))


def signs(p, u, k, ell, b, c, r, xi):
    left = {"(SS)C": 1, "C": -xi, "tXC": -k}
    h = {"(SS)C": 1, "S(SC)": -1}
    mid = {"S(SC)": p, "S(XX)": -u, "tSF": -r}
    right = {"(SX)X": 1, "tCX": -ell}
    h2 = {"(SX)X": 1, "S(XX)": -1}
    diff = combine((p, left), (-p, h), (-1, mid), (-u, right), (u, h2))
    assert not (set(diff)-{"C", "tXC", "tCX", "tSF"})
    assert diff.get("C", 0) == -p*xi
    assert (diff.get("tXC", 0)+diff.get("tCX", 0))*b+diff.get("tSF", 0)*c == (
        (ell*u-k*p)*b+r*c)


def units(args, n):
    p, u, k, ell, b, c, r, xi = args
    s, x, a, f, z, w, odd, m, g = (Q(i+n, n*i+2)*(-1)**(i*n) for i in range(1, 10))
    rad = m*g
    pm, um = p*x*x/z, u*s*a/z
    km, lm = k*s*s/(rad**2*x), ell*s*x/(rad**2*a)
    bm, cm = b*x*a/w, c*s*f/w
    rm = r*s*x**2*a/(rad**2*z*f)
    delta = ell*u-k*p
    delta_m = lm*um-km*pm
    assert rm/delta_m == (r/delta)*(x*a/(s*f))
    j, jm = delta*b+r*c, delta_m*bm+rm*cm
    assert jm == j*s**2*x**2*a/(rad**2*z*w)
    du = Q(5, 13)
    du_m = du*odd/(m*m*g*w)
    if j:
        ac = -p*xi*du/j
        assert (g*odd/a)*ac == -pm*(s*s*xi)*du_m/jm
    if c:
        assert (j == 0) == (bm/cm == -rm/delta_m)


if __name__ == "__main__":
    table()
    cases = 0
    for p, u, b, c in product(range(-2, 3), repeat=4):
        k, ell = Q(-1), Q(-3, 4)
        if ell*u == k*p:
            continue
        r = Q(-2, 3)*p + Q(1, 2)*u
        assert r/(ell*u-k*p) == Q(-2, 3)
        args = p, u, k, ell, b, c, r, Q(2, 7)
        signs(*args)
        units(args, cases+1)
        cases += 1
    print("Second arrow: 11 cuts and %d homogeneous identities passed" % cases)
