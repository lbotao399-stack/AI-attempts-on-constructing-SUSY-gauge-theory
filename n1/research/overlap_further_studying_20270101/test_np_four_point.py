"""Exact finite checks of the four-point relation. No estimates of the AP values."""
from fractions import Fraction as Q
from itertools import product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from test_np_translation_square import combine, hits, LINES


def geometry():
    for n in (5, 10, 37, 111):
        r, t, s = n*n, n, 1
        pts = [(s, 0, r-s, 0), (s, 0, t, t), (t-s, t, t, t),
               (r-t, t, r-t+s, t), (r-t, t, r-s, 0)]
        for i, (x, h, y, k) in enumerate(pts):
            assert min(x, y-x, r-y) >= s
            if i in (0, 1):
                assert x == s and y >= t
            if i in (2, 3):
                assert h == k == t and y-x == s
            if i in (4, 0):
                assert r-y == s and x <= r-t
        for i, (a, b) in enumerate(zip(pts, pts[1:]+pts[:1])):
            assert tuple(v-u for u, v in zip(a, b)) == (
                (0, 0, t+s-r, t), (t-2*s, t, 0, 0), (r-2*t+s, 0, r-2*t+s, 0),
                (0, 0, t-2*s, -t), (s+t-r, -t, 0, 0))[i]


def signs():
    edges = [{"PE1D": 1, "PE0D": -1, "xi_path": 1}, {"int1": 1},
             {"AQ3D": 1, "AQ2D": -1}, {"int2": 1},
             {"AB0R": 1, "AB3R": -1}]
    corner = {"AB0R": 1, "PE0D": -1, "xi_R": -1}
    triple1 = {"PE1D": 1, "AQ2D": -1, "int1": 1}
    triple2 = {"AQ3D": 1, "AB3R": -1, "int2": 1}
    rest = combine(*[(1, e) for e in edges], (-1, corner), (-1, triple1), (-1, triple2))
    assert rest == {"xi_R": 1, "xi_path": 1}
    for idx, terms in enumerate((triple1, triple2)):
        maps = ({"PE1D": {"0": 1, "xi": -1, "kXX": -1},
                 "AQ2D": {"1": 1, "lSC": -1}, "int1": {"1": 1, "0": -1}},
                {"AQ3D": {"0": 1, "lCX": -1},
                 "AB3R": {"1": 1, "mSF": -1}, "int2": {"1": 1, "0": -1}})
        assert combine(*[(v, maps[idx][k]) for k, v in terms.items()]) == (
            {"xi": -1, "kXX": -1, "lSC": 1}, {"lCX": -1, "mSF": 1})[idx]


def orders():
    for b in (1, 1000, 10**8):
        eta = Q(1, 4000*b)
        length = int(80/eta)+1
        bl = length**3
        rho = eta/(100*bl)
        order = int(100/rho)+1
        bk = order**5
        lam = eta/(100*bk)
        last = int((200+order)/lam)+1
        eps = lam/100
        alpha = (1+eta)*(1+rho)-1
        assert alpha*max(100, b) < Q(1, 8)
        assert eta*length-70-bl*rho*(1+eta) > 2
        assert rho*order > 99 and last*lam > 100+order
        assert lam*bk < Q(1, 8) and rho*bl < eta/8
        for i, j, near in product((-20, 0, order), (-20, 0, last), (False, True)):
            i1, i2 = (i, 0) if near else (0, i)
            assert 1+i*alpha-lam*bk-4*eps > Q(1, 2)
            for z in (lam, alpha):
                assert 1+(alpha-z)*i1+alpha*i2+z*j-4*eps > Q(1, 2)


def relation():
    for k in range(1, 17):
        assert all((a, b) != (16-k, 7) for a, b in LINES.values())
    assert not hits(9, 5, 3) and not hits(13, 9, 3)
    cases = 0
    for p, u, b, c in product(range(-2, 3), repeat=4):
        ell, k, r, d, du, xi = map(Q, (-3, -1, -2, 5, 7, 9))
        delta = ell*u-k*p
        j = delta*b+r*c
        if not delta or (not j and p):
            continue
        g = Q(u*3)
        v = 3*j*d/(delta*du)
        if p == 0:
            assert delta/d*v+(-r/u*c-ell*b)/du*g == 0
            assert bool(v) == bool(j)
        else:
            az = -p*xi*d/(v*delta)
            ac = -p*xi*du/j
            assert g*az == u*ac
        n = 1+cases
        s, x, y, z, a, f, w, t, o, m, h = (
            Q((-1)**(i*n)*(i+2*n), i*n+1) for i in range(1, 12))
        gm, vm = s*t/o*g, y*x/o*v
        dm, dum = y/z/(m*m*h)*d, t/w/(m*m*h)*du
        pm, um = x*x/z*p, s*a/z*u
        lm, km = s*x/(m*h)**2/a*ell, s*s/(m*h)**2/x*k
        rm = s*x*x*a/((m*h)**2*z*f)*r
        delta_m = lm*um-km*pm
        jm = delta_m*x*a/w*b+rm*s*f/w*c
        assert gm*jm*dm == um*vm*delta_m*dum
        cases += 1
    return cases


if __name__ == "__main__":
    geometry()
    signs()
    orders()
    print("Four-point Ward identity: polygon, signs, scaled cuts, powers and",
          relation(), "line changes passed")
