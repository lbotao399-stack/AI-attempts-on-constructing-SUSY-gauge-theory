"""Exact finite Gram and oriented Pfaffian checks, no probabilistic simulation."""
from pathlib import Path
from runpy import run_path

import sympy as s

if not __debug__:
    raise RuntimeError("assertions required")
I, R = s.I, s.Rational
z = s.zeros
eye = s.eye
diag = s.diag


def clean(M):
    return M.applyfunc(s.cancel)


def psd(M):
    M = clean(M)
    assert M == M.H
    # Exact Hermitian elimination including null pivots.
    while M.rows:
        a = M[0, 0]
        assert a.is_nonnegative
        if a == 0:
            assert M[0, :].is_zero_matrix
            M = M[1:, 1:]
        else:
            M = clean(M[1:, 1:] - M[1:, :1]*M[:1, 1:]/a)


def exact_gram():
    # Two-dimensional retained spaces, three height groups of ranks 1,2,2.
    # F and Z are physical-row factors in fixed unitary fine frames, with a
    # rank loss in the third group. Inter-height matrices do not commute.
    groups = [
        (s.Matrix([1, I]), s.Matrix([[1, 2]]), eye(1), R(4, 3), 1),
        (s.Matrix([[2, 1], [0, 1]]), s.Matrix([[1, 0], [I, 1]]),
         s.Matrix([[0, I], [1, 0]]), R(12, 5), R(3, 4)),
        (s.Matrix([[0, 1], [0, 2]]), s.Matrix([[1, 1], [1, 1]]),
         diag(1, -I), R(8, 15), R(1, 3))]
    q = R(1, 7)
    data, vs, bases = [], [], []
    cost, budget = 0, 0
    for F, Z, U, k, b in groups:
        assert U.H*U == eye(U.rows)
        A = clean(F*(k*U)*Z)
        v = b*A.vec()
        L, H = s.kronecker_product(eye(2), F*F.H), s.kronecker_product((Z.H*Z).T, eye(2))
        assert L*H == H*L
        D = clean(b*b/q*L*(L+H).pinv()*H)
        psd(D)
        P = clean(D*D.pinv())
        assert clean(P*v) == v
        # Exact rank factor: coordinates on a possibly nonorthogonal basis.
        Q = s.Matrix.hstack(*D.columnspace())
        bases.append(Q)
        vs.append(clean(Q.pinv()*v))
        data.append(D)
        q1 = s.cancel((v.H*D.pinv()*v)[0])
        q2 = s.cancel(q*((F.pinv()*A).norm()**2 + (A*Z.pinv()).norm()**2))
        assert q1 == q2
        cost += q1
        budget += q*k*k*((F.norm()**2)+(Z.norm()**2))
    assert cost <= budget and data[0]*data[1] != data[1]*data[0]
    B = diag(*bases)
    D = diag(*data)
    U = s.Matrix.hstack(*bases)
    y = s.Matrix.vstack(*vs)
    J0 = clean(B.H*D.pinv()*B + U.H*U)
    assert s.cancel((y.H*J0*y)[0] - cost - (U*y).norm()**2) == 0
    # The continuous Gram at x=(pi,2pi,3pi), tau=1 has off-diagonal 1
    # and diagonal 3/2. Integrate its trigonometric form independently.
    t = s.Symbol("t", real=True)
    C = s.Matrix([s.cos(s.pi*(i+1)*t)-1 for i in range(3)])
    Ht = (C*C.T).applyfunc(lambda e: s.integrate(e, (t, -1, 1))/2)
    assert Ht == s.ones(3) + eye(3)/2
    J = clean(J0 + 9 * B.H*s.kronecker_product(Ht, eye(4))*B)
    inv0, inv = clean(J0.inv()), clean(J.inv())
    xi = s.cancel((y.H*J*y)[0])
    tests = [(1, 0, 0), (0, 1, 1), (1, 1, 1), (1, R(1, 2), 0), (I, -1, -I)]
    for w in tests:
        W = s.Matrix.hstack(*(a*Q for a, Q in zip(w, bases)))
        A = clean(W*y)
        pred = clean(W*inv*W.H)
        psd(clean(xi*pred - A*A.H))
        before = clean(W*inv0*W.H)
        psd(before - pred)
        raw = sum((abs(a)**2*d for a, d in zip(w, data)), z(4))
        cross = sum((a*d for a, d in zip(w, data)), z(4))
        assert clean(before-raw+cross*(eye(4)+sum(data, z(4))).inv()*cross.H) == z(4)
        if set(w) <= {0, 1}:
            L, H = cross, sum(data, z(4))-cross
            for Q in (z(4), eye(4), diag(1, 0, 1, 0), diag(0, 1, 0, 1)):
                psd((eye(4)-Q)*L*(eye(4)-Q) + Q*(eye(4)+H)*Q-before)
        # The optimal direction really attains the upper bound.
        u = s.Matrix([1, I, 3, -I])
        trial = clean(inv*W.H*u)
        m = s.cancel((u.H*pred*u)[0])
        assert m > 0 and s.cancel((trial.H*J*trial)[0]) == m
        assert s.cancel((u.H*W*trial)[0]) == m
    print("exact complex Gram, ranks", [b.cols for b in bases],
          "two-sided cost", cost, "budget", budget, "masks", len(tests))


def joint_minors():
    # Independent two-height cofactor reconstruction for each complex entry.
    lib = run_path(str(Path(__file__).resolve().parents[1] / "check.py"))
    pf, C, J, one, orient = (lib[k] for k in ["pfaffian", "C", "J", "identity", "orientation"])
    f = s.Matrix([[1+I, 0, 2, 1, I, 0]]).row_join(z(1, 6))
    g = z(1, 6).row_join(s.Matrix([[2, I, -1, 1, 2-I, 1]]))
    tested, tops, signed = 0, 0, 0
    for zp, zm in [(0, 0), (1, 1), (2, 0), (0, 2), (2, 2)]:
        D = one.copy()
        zeros = [*range(2*zp), *range(6, 6+2*zm)]
        for r in zeros:
            D[r, r] = 0
        for l, (c, v) in enumerate([lib["block1"], lib["block2"], lib["block2"]][:3-max(zp, zm)]):
            for a in range(2):
                i, j = 2*(zp+l)+a, 6+2*(zm+l)+a
                D[i, i], D[j, j], D[i, j], D[j, i] = c*c, c*c, c*v, -c*v
        p = pf(C*D)/orient
        heights = (D.T*D).diagonal()
        blocks = [diag(*(int(v == h) for v in heights)) for h in set(heights)]

        def word(*rows):
            F = s.Matrix.vstack(*rows)
            full = (C*D).row_join(-F.T).col_join(F.row_join(F*C*F.T))
            return s.expand(pf(full)/orient)
        if zeros:
            assert word(*(one[r, :] for r in zeros)) != 0 and p == 0
            tops += 1
        square = -word(f, f.conjugate()*J, g, g.conjugate()*J)
        assert square >= 0 and ((zp, zm) != (1, 1) or square > 0)
        for E in blocks:
            low = word(f*E, g)
            if zeros:
                assert low == 0
            for H in blocks:
                if E == H:
                    continue
                high = word(f*H, g)
                cross = -word(f*E, f.conjugate()*J*H, g*E, g.conjugate()*J*H)
                assert s.expand(p*cross-low*high.conjugate()) == 0
                if not zeros:
                    assert s.expand(low-p*(f*E*(D.inv()-one)*(-C)*g.T)[0]) == 0
                    signed += int(s.im(cross) != 0)
                tested += 1
    assert signed >= 2
    print("undivided ordered crosses", tested, "nonreal", signed, "singular tops", tops)


if __name__ == "__main__":
    exact_gram()
    joint_minors()
