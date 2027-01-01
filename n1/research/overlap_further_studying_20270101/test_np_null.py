"""Finite supercharge checks. No estimate of the low-energy spectrum."""
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parent))
from axial_inversion import Q, add, eye, product, zero


def run():
    # 0 is an invariant vector. Pair the next four even/odd doublets.
    n = 9
    par = [0] + [0, 1]*4
    q, r = zero(n, n), zero(n, n)
    shells = []
    for i, f in enumerate((Q(2), Q(1), Q(1, 2), Q(1, 4))):
        x = 2*i+1
        q[x+1][x], r[x][x+1] = f, 1/f
        shell = zero(n, n)
        shell[x][x] = shell[x+1][x+1] = 1
        shells.append(shell)
    p = zero(n, n)
    p[0][0] = 1

    def delta(a, b):
        return add(product(q, a), product(a, q), -(-1)**b)

    def homotopy(a, b, r=r, p=p):
        return add(product(r, a), product(product(p, a), r), (-1)**b)

    def sandwich(a, b):
        return product(product(a, b), a)

    assert delta(r, 1) == add(eye(n), p, -1)
    count = 0
    for x in range(n):
        for y in range(n):
            b = par[x] ^ par[y]
            a = zero(n, n)
            a[x][y] = 1
            d = delta(a, b)
            total = add(delta(homotopy(a, b), b^1), homotopy(d, b^1))
            assert total == add(a, sandwich(p, a), -1)
            if b or d == zero(n, n):
                continue
            assert delta(d, 1) == zero(n, n)
            fs = eye(n)
            for proj in shells:
                rs = product(r, proj)
                fs2 = add(fs, proj, -1)
                piece = add(product(product(rs, d), fs),
                            product(product(fs2, d), rs), -1)
                assert delta(piece, 0) == add(sandwich(fs, d),
                                             sandwich(fs2, d), -1)
                fs = fs2
                count += 1
            assert fs == p
    for j in range(1, 15):
        root = Q(1, 2**j)
        s, t = root**8, root**2
        assert root**4 * root == s/(t*root) == root**5
        assert root**5/root**4 == root
    print("Null inverse: 81 graded matrix units and", count, "shell steps passed")


if __name__ == "__main__":
    run()
