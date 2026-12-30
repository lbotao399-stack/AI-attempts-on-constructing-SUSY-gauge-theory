"""Exact sheet and leading Schur tests. This is not the full interacting sign."""
from itertools import combinations, product
import json

import sympy as sp
from sympy.physics.matrices import msigma


N = 96
RADIUS = N // 32
CENTERS = tuple((2*i+1)*N//8 for i in range(4))
I = sp.I
X, Y, Z = (msigma(j) for j in (1, 2, 3))
PAULI = (X, Y, Z)
E = sp.eye(4)
GAMMA = tuple(sp.kronecker_product(Y, p) for p in PAULI) + (
    sp.kronecker_product(X, sp.eye(2)),)
CHIR = sp.kronecker_product(Z, sp.eye(2))
CHARGE = -sp.kronecker_product(Z, I*Y)
AXES = range(4)


def clean(m):
    return m.applyfunc(sp.expand)


def pf4(m):
    assert clean(m + m.T) == sp.zeros(4)
    return sp.expand(m[0, 1]*m[2, 3] - m[0, 2]*m[1, 3] + m[0, 3]*m[1, 2])


def adjoint(u):
    return sp.Matrix(3, 3, lambda i, j:
                     sp.trace(PAULI[i]*u*PAULI[j]*u.H)/2)


def generator(u):
    # Infinitesimal conjugation by exp(t u/2).
    return sp.Matrix(3, 3, lambda i, j:
                     sp.trace(PAULI[i]*(u*PAULI[j] - PAULI[j]*u))/4)


def sheet():
    # AP forward difference D f(s) = f(s+1)-f(s), with f(N)=-f(0).
    d = -sp.eye(N)
    for s in range(N):
        d[s, (s+1) % N] = 1 if s+1 < N else -1
    inv = sp.Matrix(N, N, lambda s, t: sp.Rational(1 if s > t else -1, 2))
    assert d*inv == inv*d == sp.eye(N)
    odd = (inv - inv.T)/2
    assert odd == inv + sp.eye(N)/2
    assert odd == sp.Matrix(N, N, lambda s, t: sp.sign(s-t)/2)
    # Four translated disjoint positive tents. Distinct-post contractions
    # are unchanged by deleting the forward inverse's diagonal contact.
    posts = sp.Matrix(N, 4, lambda s, i:
                      sp.Rational(max(0, RADIUS-abs(int(s)-CENTERS[i])), RADIUS))
    assert sp.ones(1, N)*posts == RADIUS*sp.ones(1, 4)
    assert max(abs(z) for z in d*posts) == sp.Rational(32, N)
    for i, j in combinations(AXES, 2):
        assert posts[:, i].dot(posts[:, j]) == 0
    raw = posts.T*inv*posts/N
    kernel = posts.T*odd*posts/N
    assert (raw - kernel).is_diagonal()
    assert kernel == sp.Matrix(4, 4, lambda i, j: sp.Rational(RADIUS**2, 2*N)*sp.sign(i-j))
    assert raw + raw.T == -(posts.T*posts)/N
    return posts, raw, kernel


def difference(poly, t):
    return sp.expand(sum((-1)**sum(bits)*poly.subs(dict(zip(t, bits)))
                         for bits in product((0, 1), repeat=4)))


def sector(axes, posts, raw, kernel):
    # I-wrap in v and J-wrap in its complement. e3 is the sole
    # periodic combined color. The J/2 perturbation maps it to e1.
    v = tuple(int(i in axes) for i in AXES)
    deck = tuple(-I*(X if bit else Y) for bit in v)
    flux = tuple(v[i] ^ v[j] for i, j in combinations(AXES, 2))
    for (i, j), bit in zip(combinations(AXES, 2), flux):
        assert deck[i]*deck[j] == (-1)**bit*deck[j]*deck[i]
    mix, other = generator(-I*Y), generator(-I*X)
    assert mix[:, 2] == sp.Matrix([1, 0, 0]) and mix[2, 0] == -1
    assert mix[2, 2] == 0
    assert (mix*other)[2, 2] == (other*mix)[2, 2] == 0
    for i, h in enumerate(deck):
        spin = -adjoint(h)
        sign = (-1)**v[i]
        assert spin == sp.diag(sign, -sign, 1)
        assert spin*mix*spin.T == sign*mix
        # A lattice period shifts s=v.x by v_i N on the AP lift.
        for s in range(N):
            turn, s0 = divmod(s+v[i]*N, N)
            assert (-1)**turn*posts[s0, :] == sign*posts[s, :]

    w = len(axes)
    a, b = [i for i in AXES if i not in axes][:2]
    ga, gb = GAMMA[a], GAMMA[b]
    gv = sum((GAMMA[i] for i in axes), sp.zeros(4))
    axial = clean(ga*gv*gb)
    assert clean(axial.H*axial) == w*E
    assert clean(CHIR*axial + axial*CHIR) == sp.zeros(4)
    assert clean(axial + axial.H) == sp.zeros(4)

    # In the leading forward model D0=g gamma(v) D, the intermediate
    # inverse is D^-1 gamma(v)/(g w). Contract both mixed color vertices
    # and the Schur minus sign. Use a formal positive slope g.
    t = sp.symbols('t0:4', real=True)
    g = sp.Symbol('g', positive=True)
    def schur(k, dirs):
        s = sp.zeros(4)
        for i, j in product(AXES, repeat=2):
            s -= g*mix[2, 0]*mix[0, 2]*k[i, j]*t[i]*t[j]*dirs[i]*gv*dirs[j]/w
        return clean(s)

    dirs = (ga, ga, gb, gb)
    s = schur(kernel, dirs)
    assert schur(kernel, (ga,)*4) == sp.zeros(4)
    amplitude = sp.Rational(RADIUS**2, N)*g
    poly = (t[0]+t[1])*(t[2]+t[3])
    assert clean(s + amplitude*poly*axial/w) == sp.zeros(4)
    # Pf(C) for this isolated block is not the full lattice orientation.
    # The normalized degree-four quantity is the chiral determinant.
    ch = s[:2, 2:]
    norm2 = amplitude**2/w
    assert clean(ch.H*ch - norm2*poly**2*sp.eye(2)) == sp.zeros(2)
    det = sp.expand(ch.det())
    assert sp.expand(det - norm2*poly**2) == 0
    assert pf4(CHARGE*s) == sp.expand(pf4(CHARGE)*det)
    assert sp.expand(s.det() - det**2) == 0
    assert difference(det, t) == 4*norm2
    assert difference(schur(raw, dirs)[:2, 2:].det(), t) == 4*norm2
    assert difference(det**2, t) == 196*norm2**2
    assert sp.expand(det).coeff(t[0]*t[1]*t[2]*t[3]) == 4*norm2
    # A mixed finite difference and a derivative of the square differ.
    assert sp.Poly(det**2, *t).coeff_monomial((1, 1, 1, 1)) == 0
    # Interlacing a,b,a,b cancels the multilinear coefficient.
    crossed = schur(kernel, (ga, gb, ga, gb))
    assert difference(crossed[:2, 2:].det(), t) == 0
    return flux


def main():
    assert sp.prod(GAMMA) == CHIR
    assert all(m.H == m and m.T*CHARGE == -CHARGE*m for m in GAMMA)
    for i, j in product(AXES, repeat=2):
        assert GAMMA[i]*GAMMA[j]+GAMMA[j]*GAMMA[i] == 2*int(i == j)*E
    posts, raw, kernel = sheet()
    labels = set()
    for w in (1, 2):
        for axes in combinations(AXES, w):
            if w == 2 and 0 not in axes:
                continue
            labels.add(sector(axes, posts, raw, kernel))
    assert len(labels) == 7
    print(json.dumps(dict(side=N, sectors=len(labels), radius=RADIUS, centers=CENTERS,
                          post_mass=str(sp.Rational(RADIUS, N)),
                          forward_inverse=True, axial_sign=-1,
                          chiral_difference_units=4, squared_difference_units=196,
                          collinear=0, interlaced_chiral=0, mixed_color=0),
                     sort_keys=True, separators=(',', ':')))


if __name__ == '__main__':
    main()
