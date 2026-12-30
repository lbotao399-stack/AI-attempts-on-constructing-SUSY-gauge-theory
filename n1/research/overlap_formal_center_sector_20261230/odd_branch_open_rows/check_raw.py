"""Exact free Fourier tests for both rectangular open ends.

Use p along axis 4, whose chiral gamma block is the identity. At L=3
all aliases off that axis have t_l=0. Their augmentations decouple, with
invertible plus maps since their Wilson momenta are nonzero. Work on the
remaining three aliases for one of the two identical spin copies and
one free color. This is a symbol check, not an odd flat gauge field.
"""

import json

import sympy as s


def reduce_entry(z):
    return s.expand(s.radsimp(z))


def equal(a, b):
    if isinstance(a, s.MatrixBase):
        assert a.shape == b.shape
        assert all(s.expand(z) == 0 for z in a-b)
    else:
        assert reduce_entry(a-b) == 0


def gram_inverse(Z):
    # Faddeev–LeVerrier keeps the four-by-four radical arithmetic small.
    adj = s.eye(4)
    for k in range(1, 4):
        step = (Z*adj).applyfunc(s.expand)
        adj = step-s.eye(4)*s.trace(step)/k
    scalar = s.expand(s.trace(Z*adj)/4)
    assert scalar != 0
    return (adj/scalar).applyfunc(reduce_entry)


def saddle(W, R, inv, adjoint):
    # W here denotes the domain projection Pi. The full saddle matrix
    # contains the augmented map and its reflected transpose.
    F = s.eye(W.rows)-W
    zero = s.zeros(R.rows)
    lower = (R*W).applyfunc(s.expand)
    block = F.row_join(adjoint(lower)).col_join(lower.row_join(zero))
    back = F.row_join(inv).col_join(adjoint(inv).row_join(zero))
    equal(block*back, s.eye(block.rows))


def complex_wave():
    # Only the principal alias is active at p=0. For a complex wave
    # multiplier w, continue the real adjoint, not its parameter.
    w = 1+s.I/1000
    v = w/s.sqrt(3)
    W = s.diag(0, 1, 1, 0)
    AF, AG = s.diag(1, v), s.diag(v, 1)
    R = AF.row_join(AG)
    inv = (W*R.T/v**2).applyfunc(reduce_entry)
    saddle(W, R, inv, lambda m: m.T)
    equal(R*W*R.T, s.eye(2)*v**2)
    assert s.expand((R*W*R.H)[0, 0]-v**2) != 0
    equal(v*inv[2:, :]*AF, s.diag(1, 0))
    equal(v*inv[:2, :]*AG, s.diag(0, 1))


def symbol(p, box=False, displaced=False):
    # M=1. Fine order is three plus, then three minus entries.
    # The measured box is a separate control with its own theta and phase.
    q = [(p+2*s.pi*l)/3 for l in (-1, 0, 1)]
    cs, sn = [s.cos(u) for u in q], [s.sin(u) for u in q]
    c, b = s.diag(*cs), s.diag(*sn)
    H_w = (-c).row_join(s.I*b).col_join((-s.I*b).row_join(c))
    equal(H_w**2, s.eye(6))
    P = (s.eye(6)+H_w)/2  # positive sign branch since omega=1
    t = []
    for x, y in zip(cs, sn):
        h = (1+2*x)/3
        t.append(reduce_entry(h*(x-s.I*y)/s.sqrt(2) if box else h**4/s.sqrt(3)))
    t = s.Matrix(t)
    if p == 0:
        X, H = None, s.diag(0, 1)
        equal(t[0], 0)
        equal(t[2], 0)
    else:
        X = s.diag(*(reduce_entry(-s.I*y/(1-x)) for x, y in zip(cs, sn)))
        graph = s.eye(3).col_join(X)
        equal(P*graph, graph)
        xp = reduce_entry((t.H*X*t)[0])
        expected = -s.I*(s.Rational(3, 2) if box else s.Rational(143, 243))
        equal(xp, 0 if p == s.pi else expected)
        col = s.Matrix([1, xp])
        H = (col*col.H/(col.H*col)[0]).applyfunc(reduce_entry)
    equal(P**2, P)
    equal(H**2, H)
    assert s.trace(P) == 3 and s.trace(H) == 1
    # Algebraic graph perturbation only, not a model for a stationary row.
    # At p=pi alias +1 has q=pi and P=P_+.
    C = s.zeros(6)
    if displaced:
        assert p == s.pi
        C[5, 2] = s.Rational(1, 3**220)
        equal((s.eye(6)-P)*C*P, C)
    B = s.eye(6)+C
    AF, AG = s.diag(s.eye(3), t.H), s.diag(t, s.eye(1))
    R = (AF*B).row_join(AG)
    W = s.diag(P, s.eye(2)-H)
    Z = (R*W*R.H).applyfunc(reduce_entry)
    inv = (W*R.H*gram_inverse(Z)).applyfunc(reduce_entry)
    equal(R*inv, s.eye(4))
    equal(inv*R*W, W)
    saddle(W, R, inv, lambda m: m.H)
    # Check the other Gram as well, including the unused-space identity.
    Z2 = (W*R.H*R*W+s.eye(8)-W).applyfunc(s.expand)
    inverse2 = (inv*inv.H+s.eye(8)-W).applyfunc(s.expand)
    equal(Z2*inverse2, s.eye(8))
    K, T = inv[:6, :], inv[6:, :]
    hole, particle = (B*K*AG*H).applyfunc(reduce_entry), (T*AF).H.applyfunc(reduce_entry)
    equal(hole, B*K*AG)
    equal(particle*H, s.zeros(6, 2))
    equal(hole*H, hole)
    equal(particle.H*B*P, s.zeros(2, 6))
    equal((s.eye(6)-P)*hole, C*P*hole)
    equal(particle.H*P, -particle.H*C*P)
    # Each factors through a rank-one coarse space. Both are nonzero and
    # the cross Gram vanishes, so the horizontal stack has rank two.
    equal(particle.H*hole, s.zeros(2))
    assert s.expand(s.trace(hole.H*hole)) != 0
    assert s.expand(s.trace(particle.H*particle)) != 0
    if displaced:
        # In particular a naive extra fine projection changes both ends.
        equal((particle.H*P)[1, 2], -t[2]*C[5, 2])
        equal(((s.eye(6)-P)*hole)[5, 0], t[2]*C[5, 2])
        assert t[2] != 0
        return
    equal(T*AG*H, s.zeros(2))
    if X is None:
        h0, p0 = s.zeros(6, 2), s.zeros(6, 2)
        h0[4, 1] = p0[1, 0] = 1/t[1]
    else:
        h0 = t.col_join(X*t)*H[:1, :]
        p0 = (-X.H*t).col_join(t)*(s.eye(2)-H)[1:, :]
    equal(hole, h0)
    equal(particle, p0)
    equal(particle.H*P, s.zeros(2, 6))
    equal(hole.H*(s.eye(6)-P), s.zeros(2, 6))
    size = reduce_entry(s.trace(hole.H*hole))
    equal(size, s.trace(particle.H*particle))
    return str(size)


def principal_pole():
    # u=tan(p/6), so X_0=-i/u. Write X'=a/u * (-i) to take
    # the removable limit of both true smooth ends without inverting u=0.
    u = s.Symbol("u", real=True)
    a = 0
    for l in (-1, 0, 1):
        z = (u+l*s.sqrt(3))/(1-l*s.sqrt(3)*u)
        t = ((3-z**2)/(3*(1+z**2)))**4/s.sqrt(3)
        if l == 0:
            t0 = t
        a += t**2*s.cancel(u/z)
    equal(a.subs(u, 0), s.Rational(1, 3))
    # X_0 P_+ H and -X_0^* P_- (1-H), with their t_0 factors.
    left = -s.I*t0*s.Matrix([[u, s.I*a]])/(u**2+a**2)
    right = -s.I*t0*s.Matrix([[s.I*a, u]])/(u**2+a**2)
    equal(left.subs(u, 0), s.Matrix([[0, s.sqrt(3)]]))
    equal(right.subs(u, 0), s.Matrix([[s.sqrt(3), 0]]))
    # Without the coarse graph projections both residues are nonzero.
    equal(s.cancel(u*t0*(-s.I/u)).subs(u, 0), -s.I/s.sqrt(3))


def main():
    principal_pole()
    complex_wave()
    smooth = [symbol(p) for p in (0, s.pi/2, s.pi)]
    box = [symbol(p, box=True) for p in (0, s.pi/2)]
    symbol(s.pi, displaced=True)
    assert smooth == ["3", "69507/39749", "683/6561"]
    assert box == ["2", "76/39"]
    # Principal alias contribution to the inverse cell transform at p=0.
    # This is a cell symbol, not an absolute position-kernel estimate.
    for L in (3, 9, 27, 81):
        t0 = 1/s.sqrt(L)
        equal((1/(L**2*t0))**2*L**3, 1)
        for M in (1, 3, 9):
            measured = s.sqrt(s.Rational(M+1, L*M+1))
            equal((1/(L**2*measured))**2*L**3, s.Rational(L*M+1, L*(M+1)))
    print(json.dumps(dict(aliases=3, augmented_rank=4, box_norm2=box,
                          changed_raw_ends=2, pole_residue2="1/3",
                          reflected_wave=True, saddle_rank=12,
                          smooth_norm2=smooth, stacked_rank=2,
                          sympy=s.__version__, zero_cell_scale2="L^-3"),
                     sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()
