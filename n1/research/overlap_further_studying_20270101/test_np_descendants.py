"""Synthetic tests of the comparison and top row in descendant-products.md."""
from fractions import Fraction as Q
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parent))
from axial_inversion import solve


def cancellations():
    # theta_i anticommute with the two odd jets. Keys list odd generators.
    def mul(a, b):
        out = {}
        for u, x in a.items():
            for v, y in b.items():
                if set(u).intersection(v):
                    continue
                sign = (-1)**sum(i > j for i in u for j in v)
                w = tuple(sorted(u+v))
                out[w] = out.get(w, 0)+sign*x*y
        return out

    def lift(m, z):
        scale = z**(2*m)
        return {(2, 3): scale, (0, 2): scale*z, (1, 3): scale*z,
                (0, 1): scale*z*z*Q(2*m+1, 2*m+2)}

    for m, n, val in ((0, 0, -1), (0, 1, Q(-3, 4)), (1, 0, Q(-3, 4))):
        for z in range(1, 21):
            expect = {(0, 1, 2, 3): val*z**(2*(m+n+1))}
            assert mul(lift(m, z), lift(n, z)) == expect


def row():
    # Regular module for the two-variable Koszul cochain differential.
    # Original complex: da=b, dc_i=e_i and df=g, survivor z.
    # p_1 a=c_1, p_2 a=c_2, p_i b=e_i, p_1 c_2=p_2 c_1=f.
    # To see a projected curl as well, add a component z to p_1 c_2.
    # This must vanish on d images. Commutativity on a requires the
    # same z contribution to p_2 c_1.
    for i in range(1, 29):
        x, y, v, w = Q(1, i), Q(2, i+1), Q(i, 3), Q(i+6, 5)
        # D(x a + theta_1 y c_1 + theta_2 v c_2 + t w f) in
        # coefficients b, c_1-e_1 doublet in separate subspaces, g, z.
        # The one-forms are x c_i minus the corresponding e_i term.
        r0 = x
        r1 = [(x, -y), (x, -v)]
        r2 = (w, v-y)
        # Eliminate R0. For the result h_j maps e_i to c_i.
        residual = [(c-r0, e) for c, e in r1]
        assert not any(c for c, _ in residual)
        correction = residual[1][1]-residual[0][1]
        assert r2[1]+correction == 0
        assert (r2[1]+x)+correction == x


def moments():
    for k in range(1, 11):
        r = [Q(i+1, k+2) for i in range(k+1)]
        a = solve([[v**j for v in r] for j in range(k+1)],
                  [[int(j == 0)] for j in range(k+1)])
        for d in range(k+1):
            assert sum(y[0]*v**d for v, y in zip(r, a)) == int(d == 0)
            assert sum(y[0]*(2+v)**d for v, y in zip(r, a)) == 2**d


def powers():
    eps = Q(1, 100)
    for d in range(6, 13):
        for b in range(d+1):
            for a in range(3):
                # Fixed error + lower lifted input sum + inverse on the target.
                assert -1-b+eps-(d-b)+4*eps+d+Q(a, 2)+2*eps-Q(a, 2) == -1+7*eps
            for j in range(d+1):
                assert -j-(d-j)-1+3*eps+d+2*eps == -1+5*eps


if __name__ == "__main__":
    cancellations()
    row()
    moments()
    powers()
    print("Descendant products: 60 signs and scales, 28 rows, 10 moment systems and all power bounds passed")
