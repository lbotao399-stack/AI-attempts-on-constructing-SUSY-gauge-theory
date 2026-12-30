"""Exact algebra tests for fixed projections in the Hermitian overlap comparison.

For rank r = nullity, complete kernel columns V to an orthonormal basis [V W].
With P = FF*, K = W A W*, factor K + uP using [F W] diag(u I_r,A) [F W]*.
The determinant is u^r det(A) |det(V* F)|^2, since [V W]*[F W] is block
triangular with identity lower right. This includes r=0 and singular V* F.
If nullity exceeds r, rank subadditivity leaves a kernel for every u.

The fixtures test signed determinants. They give no probability estimate,
no Pfaffian orientation prescription and no integrated sector comparison.
"""
import json

import sympy as s


u = s.Symbol("u")
I, Q = s.I, s.Rational


def equal(a, b):
    """Entrywise exact equality, including Gaussian rationals and radicals."""
    assert all(s.cancel(x) == 0 for x in a - b)


def check(k, f, v):
    """Use the characteristic polynomial independently of the positive shift."""
    n, r, q = k.rows, f.cols, v.cols
    assert r in (0, 2) and r <= q
    p = f * f.H
    equal(f.H * f, s.eye(r))
    equal(v.H * v, s.eye(q))
    equal(p * p, p)
    equal(p.H, p)
    equal(k.H, k)
    equal(k * v, s.zeros(n, q))
    assert n - k.rank() == q
    actual = (k + u * p).det(method="berkowitz")
    if q > r:
        assert s.expand(actual) == 0
        return {"nullity": q, "rank_P": r, "det": "0"}
    char = k.charpoly()
    pseudo = s.cancel((-1)**(n-q) * char.nth(q))
    assert pseudo != 0 and all(char.nth(j) == 0 for j in range(q))
    gram = s.cancel((v.H * p * v).det())
    overlap = (v.H * f).det()
    assert s.cancel(gram - overlap * s.conjugate(overlap)) == 0
    assert s.cancel(actual - u**r * pseudo * gram) == 0
    return {"nullity": q, "rank_P": r, "pseudo": str(pseudo),
            "gram": str(gram), "coefficient": str(s.cancel(pseudo * gram))}


def symbolic_rotation():
    # Rotate two principal planes independently, keeping P fixed. Before
    # c^2+s^2=d^2+t^2=1, the columns need not be normalized, but the
    # determinant expansion still holds directly for W A W* + u P.
    c, d, a, b, x, y, r, t = s.symbols("c d a b x y r t", real=True)
    w = s.Matrix([[I*r, 0], [0, -I*t], [c, 0], [0, d]])
    v = s.Matrix([[c, 0], [0, d], [I*r, 0], [0, -I*t]])
    p = s.diag(1, 1, 0, 0)
    active = s.Matrix([[a, x+I*y], [x-I*y, b]])
    equal(w.H*v, s.zeros(2))
    equal(w.H*w, s.diag(c*c+r*r, d*d+t*t))
    equal(v.H*v, w.H*w)
    gram = (v.H*p*v).det()
    assert gram == c*c*d*d
    k = w*active*w.H
    det = (k + u*p).det(method="berkowitz")
    assert s.expand(det - u*u*gram*(a*b-x*x-y*y)) == 0
    return "u^2*c^2*d^2*(a*b-x^2-y^2)"


def sign_rotation():
    # A paired half-overlap algebra fixture. No claim of a realizing link field.
    # The involution and its eigenvectors rotate, while F stays fixed.
    chir = s.diag(*([1]*4 + [-1]*4))
    j = s.diag(*([s.Matrix([[0, 1], [-1, 0]])]*4))
    sig = s.diag(-s.eye(2), s.kronecker_product(
        Q(1, 5)*s.Matrix([[3, 4], [4, -3]]), s.eye(2)), -s.eye(2))
    f = s.eye(8)[:, :2]
    phase = s.diag(3+4*I, 3-4*I)/5
    output = {}
    for name, c, t in (("aligned", 1, 0), ("tilted", Q(3, 5), Q(4, 5)),
                       ("orthogonal", 0, 1)):
        rot = s.BlockMatrix([[c*s.eye(2), -t*phase.H],
                             [t*phase, c*s.eye(2)]]).as_explicit()
        change = s.diag(rot, s.eye(4))
        equal(change.H*change, s.eye(8))
        sigma = (change*sig*change.H).applyfunc(s.expand)
        equal(sigma.H, sigma)
        equal(sigma*sigma, s.eye(8))
        d = (s.eye(8) + chir*sigma)/2
        equal(j*d.conjugate(), d*j)
        equal(2*d.H*d, d + d.H)
        k, v = chir*d, change*f
        result = check(k, f, v)
        assert result["pseudo"] == "16/25" and result["gram"] == str(c**4)
        output[name] = result
    # Six zeros with two available projection columns, preserving paired slots.
    sigma = s.diag(-s.eye(4), s.eye(2), -s.eye(2))
    output["surplus"] = check((chir+sigma)/2, f, s.eye(8)[:, :6])
    return output


def signed_fixture():
    # A general Hermitian example with negative signed pseudodeterminant.
    # F is complex and non-coordinate. Losing one direction suffices to fail.
    e = s.eye(5)
    k = s.diag(0, 0, -2, 3, 5)
    v = e[:, :2]
    f = ((3*I*e[:, 0] + 4*e[:, 2])/5).row_join(e[:, 1])
    result = check(k, f, v)
    assert result["coefficient"] == "-54/5"
    assert check(-k, f, v)["coefficient"] == "54/5"
    f[:, 1] = e[:, 3]
    assert (v.H*f).rank() == 1
    assert check(k, f, v)["coefficient"] == "0"
    return result


def magnetic_mode():
    # Actual N=2 four-AP (I,J,1,1) wrap background, third adjoint color.
    # Combined signs (+,+,-,-), mode p=(0,0,pi/2,pi/2), Wilson scalar 1.
    # This is one spin block only. H^2=3, so sign(H)=H/sqrt(3).
    one = s.eye(4)
    chir = s.diag(1, 1, -1, -1)
    sx = s.Matrix([[0, 1], [1, 0]])
    sy = s.Matrix([[0, -I], [I, 0]])
    g3 = s.kronecker_product(sy, s.diag(1, -1))
    g4 = s.kronecker_product(sx, s.eye(2))
    h = chir * (one + I*(g3 + g4))
    equal(h.H, h)
    equal(h*h, 3*one)
    k = (chir + h/s.sqrt(3))/2
    equal(k*k, (1 + 1/s.sqrt(3))*one/2)
    result = check(k, s.zeros(4, 0), s.zeros(4, 0))
    assert s.cancel(k.det() - ((1 + 1/s.sqrt(3))/2)**2) == 0
    return result


if __name__ == "__main__":
    print(json.dumps({"symbolic": symbolic_rotation(), "paired": sign_rotation(),
                      "signed": signed_fixture(), "magnetic_block": magnetic_mode()},
                     sort_keys=True, separators=(",", ":")))
