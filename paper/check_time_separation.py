"""Exact checks on the two time-separation arguments. Requires SymPy."""
from fractions import Fraction as Q
from itertools import combinations, product
from pathlib import Path
import sys

import sympy as sp

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_reflection import gamma


def hs2(x):
    return (x.H * x).trace().expand(complex=True)


def fourth(x):
    return hs2(x * x.H)


def estimates():
    eps = Q(1, 125)
    # Lower bounds on the two positive square roots.
    a, b = Q(95, 100), Q(87, 100)
    assert 1 - 12*eps > a*a and 1 - 30*eps > b*b
    assert (a*(a+b)/100)**2 - Q(18, 4)*eps**2 == Q(109441, 10**10)
    assert Q(1, 32) - (Q(1, 6)+Q(1, 100))**2 == Q(7, 180000)
    assert Q(1, 26) > (Q(37, 200)+Q(1, 100))**2
    assert 3*Q(1, 6)**2 == Q(1, 12) and 3*Q(37, 200)**2 > Q(1, 10)
    # Each unordered axis pair carries three orthogonal spin matrices.
    for i, j in combinations(range(4), 2):
        blocks = (sp.I*gamma[j], sp.I*gamma[i], gamma[i]*gamma[j])
        assert sp.Matrix(3, 3, lambda u, v: (blocks[u].H*blocks[v]).trace()) == 4*sp.eye(3)
    for n in (3, 4, 5, 6):
        # The four signs for an axis pair have distinct net displacement.
        seen = set()
        for i, j in combinations(range(4), 2):
            for u, v in product((1, -1), repeat=2):
                end = tuple((u*(d == i)+v*(d == j)) % n for d in range(4))
                assert end not in seen
                seen.add(end)
        assert len(seen) == 24
        # Q = 1 + sum over twelve ordered products l_i l_j.
        # Reduce precisely the words that close, recording signed windings.
        unit = (0,)*4
        def step(d, k):
            return tuple(k*(i == d) for i in range(4))
        def plus(x, y):
            return tuple(a+b for a, b in zip(x, y))
        def lap(d):
            return ((unit, Q(1)), (step(d, 1), Q(-1, 2)), (step(d, -1), Q(-1, 2)))
        q = [(unit, Q(1))]
        for i, j in product(range(4), repeat=2):
            if i != j:
                q.extend((plus(x,y), a*b) for x,a in lap(i) for y,b in lap(j))
        assert sum(a for x,a in q if all(i % n == 0 for i in x)) == 13
        for d in range(4):
            sq = ((unit, Q(1, 2)), (step(d, 2), Q(-1, 4)), (step(d, -2), Q(-1, 4)))
            closed = {}
            for x,a in q:
                for y,b in sq:
                    z = plus(x,y)
                    if all(i % n == 0 for i in z):
                        closed[z] = closed.get(z, Q(0)) + a*b
            expected = {unit: Q(13, 2)}
            if n == 3:
                expected.update({step(d,k): Q(3, 4) for k in (3,-3)})
            assert closed == expected


def masks():
    count, gains = 0, 0
    for c in (0, 1, 5, 50):
        # Six time slices, two spin blocks. This is a test of the
        # skew-adjoint matrix inequality, with no gauge law assumed.
        V = sp.Matrix([[0, 1, 0], [-2, c, 1], [3, 0, -1]])
        S = sp.zeros(3).row_join(V).col_join((-V.H).row_join(sp.zeros(3)))
        if c == 0:
            # A skew nearest-neighbor chain. Its resolvent has a
            # nonzero entry three steps away.
            S = sp.Matrix(6, 6, lambda i,j: int(bool(i+1 == j))-int(bool(i == j+1)))
        I = sp.eye(6)
        D = (I+S).inv()
        assert S.H == -S and D+D.H == 2*D.H*D
        for m in (sp.Rational(1, 9), sp.Rational(1, 2), sp.Integer(1)):
            B = (I+m*S).inv()
            A = S*B
            assert A == (I-D)*(m*I+(1-m)*D).inv()
            assert I-B.H*B == m*m*A.H*A
            assert A[0, 3] != 0 and S[0, 3] == 0
            if c == 0:
                assert A[0, 3] == m*m*(1+m*m)/(1+5*m*m+6*m**4+m**6)
            for h in (sp.diag(1, -1, 1, -1, 1, -1), sp.diag(0, 1, 1, 2, 3, 5)):
                assert h*A-A*h == B*(h*S-S*h)*B
                assert hs2(h*A-A*h) <= hs2(h*S-S*h)
            for radius in (0, 1, 2):
                removed = 2*radius + 1
                out, orig, err, part, proj, total = [sp.Integer(0)]*6
                for t in range(6):
                    R = I[t, :]
                    ix = [(t+j) % 6 for j in range(-radius,radius+1)]
                    P = sp.diag(*(int(i in ix) for i in range(6)))
                    M = B[ix, :]
                    J = M.H*(M*M.H).inv()*M
                    assert J == J.H and J*J == J and (P*B)*(I-J) == sp.zeros(6)
                    assert J.trace() == P.trace() == removed
                    assert P*(I-J) == m*P*A*(I-J)
                    assert fourth(P-J) == 2*fourth(P*(I-J))
                    assert fourth(P-J) <= 2*m**4*fourth(P*A)
                    assert R*A*(I-J) == R*S*(I-P)*B*(I-J)
                    assert hs2(R*A*(I-J)) <= hs2(R*S*(I-P))
                    assert hs2(R*A*(J-P))**2 <= fourth(R*A)*fourth(J-P)
                    orig += hs2(R*S*(I-P))
                    out += hs2(R*A*(I-P))
                    err += hs2(R*A*(J-P))
                    part += fourth(R*A)
                    proj += fourth(J-P)
                    total += fourth(P*A)
                    count += 1
                assert err**2 <= part*proj
                assert total <= removed*fourth(A) and part <= fourth(A)
                assert err**2 <= 2*removed*m**4*fourth(A)**2
                gap = out - orig - err
                assert gap <= 0 or gap**2 <= 4*orig*err
                gains += int(bool(out > orig))
    assert gains >= 6
    return count, gains


if __name__ == "__main__":
    estimates()
    print("PASS spin traces, signed offsets, N=3 winding, exact margins for 1/12 and 1/10")
    count, gains = masks()
    print(f"PASS {count} projection tests, both moment estimates and the commutator identity")
    print(f"Uncorrected masked comparison reverses in {gains} examples.")
