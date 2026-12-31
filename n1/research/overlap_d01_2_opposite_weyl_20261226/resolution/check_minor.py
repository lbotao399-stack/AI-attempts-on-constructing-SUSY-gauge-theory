"""#908. Exact checks for the separated minor. No integration is simulated."""
from itertools import product, combinations
from fractions import Fraction as F
from pathlib import Path
import re
import subprocess
import sympy as s

I = s.I
J = s.Matrix([[0, 1], [-1, 0]])


def quat(a, b, c, d):
    return s.Matrix([[a + I*b, c + I*d], [-c + I*d, a - I*b]])


def pf(A):
    assert A.T == -A and A.rows % 2 == 0
    if A.rows == 0:
        return s.Integer(1)
    ans = 0
    for k in range(1, A.rows):
        if A[0, k] != 0:
            rest = [i for i in range(1, A.rows) if i != k]
            ans += (-1)**(k+1) * A[0, k] * pf(A.extract(rest, rest))
    return s.expand(ans)


def zero(A):
    assert all(s.cancel(s.expand(x)) == 0 for x in A)


def norm2(A):
    return s.expand(s.trace(A*A.H))


def determinant():
    a = s.symbols("a:16", real=True)
    U, V, R, T = [quat(*a[k:k+4]) for k in range(0, 16, 4)]
    K = U.row_join(T).col_join(R.row_join(V))
    # All four quaternionic blocks are independent.
    D = s.expand(K.det(method="berkowitz"))
    left = U.det()*V - R*U.H*T
    assert s.expand(left.det() - U.det()*D) == 0
    assert s.expand((U.det()*V - T*U.H*R).det() - U.det()*D) != 0
    # Source order X, e, h', Y. Two complete negative lines.
    A = s.zeros(4).row_join(K).col_join((-K.T).row_join(s.zeros(4)))
    order = [0, 1, 4, 5, 2, 3, 6, 7]
    assert s.expand(pf(A.extract(order, order)) - D) == 0
    # Order X, e alone has one negative sign.
    assert s.expand(-pf(A.extract(order[:4], order[:4])) - U.det()) == 0
    # Even at U=0 the off-diagonal block product remains.
    assert s.expand(D.subs(dict.fromkeys(a[:4], 0)) - R.det()*T.det()) == 0
    # A common rank-one quaternionic pole cancels in the Schur term.
    x = s.symbols("x", real=True)
    A1 = quat(2, 1, -2, 3).col_join(quat(-1, 2, 3, -2))
    A2 = quat(3, 1, 2, -1).row_join(quat(-2, 1, 3, 2))
    Dp = s.Poly(s.expand((s.eye(4)+x*A1*A2).det(method="berkowitz")), x)
    assert Dp.degree() == 2
    print("PASS 16 indeterminates, Schur order, full Pfaffian signs, pole degree")


def block_tests():
    # A finite circle-law matrix with two quaternionic height blocks.
    # It checks identities only. It is not used as an ensemble input.
    C = s.diag(-J, -J, J, J)
    chi = s.diag(1, 1, 1, 1, -1, -1, -1, -1)
    rot = s.kronecker_product(s.Matrix([[3, 4], [-4, 3]])/5, s.eye(2))
    L = s.diag(rot, s.eye(4))
    R = s.diag(5*J, 2*quat(0, 0, 0, 1))
    K0 = s.zeros(4).row_join(R).col_join((-R.H).row_join(s.zeros(4)))
    K = L*K0*L.T
    D = (s.eye(8)+K).inv()
    E = L*s.diag(1, 1, 0, 0, 1, 1, 0, 0)*L.T
    O = s.eye(8)-E
    zero(D.H*D-E/26-O/5)
    zero(K.T*C-C*K)
    zero(E.T*C-C*E)
    zero(chi*K + K*chi)
    zero(D+D.H-2*D.H*D)
    assert pf(C*D) == s.Rational(1, 26*5)
    X = s.Matrix([[1+I, 3, -I, 2, 0, 0, 0, 0]])
    Y = s.Matrix([[0, 0, 0, 0, 2-I, I, 3, -1]])
    A = s.diag(1, 1, 0, 0, 1, 1, 0, 0)
    B = s.eye(8)-A
    for v, w in [(1, 0), (I, -1), (2+I, -2+3*I), (0, 1), (1, 1)]:
        m = v*E+w*O
        W = K.inv()*m
        exact = X*m*K*C.inv()*Y.T
        pieces = [X*K*P*W*C.inv()*Q.T*(Y*K).T
                  for P, Q in product((A, B), repeat=2)]
        zero(sum(pieces, s.zeros(1))-exact)
        zero(A*(B*W-W*B)*B+A*W*B)
        G, Z = X*K, C.inv()*Y.T
        e, f = norm2(G*E), norm2(G*O)
        avg = (v*e+w*f)/(e+f)
        assert s.expand(norm2(G*(m-avg*s.eye(8))) -
                        (v-w)*s.conjugate(v-w)*e*f/(e+f)) == 0
        zero(avg*G*Z+G*(m-avg*s.eye(8))*Z-exact)
    # Exact link-argument commutator for a rotating spectral test.
    assert E*A-A*E != s.zeros(8)
    S = s.zeros(8)
    S[:2, 2:4] = s.eye(2)
    S[2:4, :2] = -s.eye(2)
    H = D.H*D
    zero(E*(S*E-E*S)*O - (E*(S*H-H*S)*O)/(s.Rational(1, 26)-s.Rational(1, 5)))
    assert E*(S*E-E*S)*O != s.zeros(8)
    print("PASS finite circle law, 4 spatial terms, noncommuting cut, complex variance")


def kernel_top():
    # A centered block has (c^2, csJ, -s^2). Check Pfaffian at c=0
    # without a divided inverse. Use the two opposite signs of C.
    C = s.diag(-J, J)
    Gamma = s.diag(1, 1, -1, -1)
    def coeff(c, t):
        D = c*c*s.eye(4) + c*t*s.zeros(2).row_join(s.eye(2)).col_join(
            (-s.eye(2)).row_join(s.zeros(2)))
        # Adjoining left ordinary sources with the inverse contact exponential.
        M = (C*D).row_join(-s.eye(4)).col_join(s.eye(4).row_join(-C.inv()))
        zero(Gamma*D*Gamma-D.T)
        def word(slots):
            idx = list(range(4)) + [4+i for i in slots]
            # A single quartet has Pf(C)=-1. Use the relative block
            # orientation. The product of all reference signs is +1.
            assert pf(C) == -1
            return pf(M.extract(idx, idx))/pf(C)
        return word(()), word((0, 3)), word(range(4)), word((0, 1))
    r = s.symbols("r", real=True)
    vals = tuple(s.factor(v) for v in coeff((1-r*r)/(1+r*r), 2*r/(1+r*r)))
    a, b = (1-r*r)/(1+r*r), 2*r/(1+r*r)
    assert all(s.cancel(x-y) == 0 for x, y in zip(vals, (a*a, a*b, -b*b, 0)))
    assert coeff(s.Integer(0), s.Integer(1)) == (0, 0, -1, 0)
    assert coeff(s.Integer(1), s.Integer(0)) == (1, 0, 0, 0)
    print("PASS undivided quartets, exact zero, complementary vacuum, centered contact")


def partitions(t):
    if not t:
        yield ()
        return
    for p in partitions(t[1:]):
        yield ((t[0],),) + p
        for j, block in enumerate(p):
            yield p[:j] + ((t[0],)+block,) + p[j+1:]


def prices():
    labels = tuple(range(6))
    charges = (1, 1, -2, -1, -1, 2)
    odd = {0, 1, 3, 4}
    def cost(block):
        p = len(set(block) & odd)
        l = len(block)-p
        if len({k//3 for k in block}) == 1 and sum(charges[k] for k in block) % 4 == 0:
            assert (p, l) == (2, 1)
            return 302
        return 11*p+120*l
    ps = list(partitions(labels))
    assert len(ps) == 203
    costs = [sum(cost(b) for b in p) for p in ps]
    assert max(costs) == 604 and costs.count(604) == 1
    for b in ps:
        assert sum(2*len(q)-1 for q in b) == 12-len(b)
    eps = F(1, 10**9)
    det = F(604, 200) + 1 + 2*eps
    old = F(302, 100)
    mixed = (F(102, 100)+old)/2
    assert mixed == F(202, 100) and det < 2*mixed
    assert (old+4)/3 == F(234, 100)
    assert mixed*51 == old+100
    print("PASS 203 label partitions, sharp, averaged and smooth exponents")


def low_counts():
    # Clear denominators in (13a) at v=1/2. Count repeated soft blocks
    # separately. The whole polynomial keeps every forced zero line.
    x = s.symbols("x")
    V = (F(0), F(1, 16), F(1, 4), F(9, 16), F(1))
    cases = 0
    for v in product(V, repeat=4):
        low = [i for i, b in enumerate(v) if b <= F(1, 4)]
        poly = s.Poly(s.prod(b+x*(1-b) for b in v), x)
        vac = poly.nth(0)
        for k in range(1, 5):
            sub = sum(s.prod((1-b if i in marks else b)
                             for i, b in enumerate(v))
                      for marks in combinations(low, k))
            assert 0 <= sub <= poly.nth(k)
            if len(low) >= k:
                assert sub >= 3**k*vac
            cases += 1
    print("PASS", cases, "low block counts with repeated and zero heights")
    # The ramp used for (13c) agrees with the exact cut at every listed
    # height. A null threshold set with eta=0 is treated by the direct bound.
    heights = [F(1, 5), F(1, 2), F(1, 2), F(17, 24), F(71, 72), F(2), F(5)]
    for j in range(361):
        r = F(1, 2) + F(j, 720)
        eta = min([F(1, 8)]+[abs(r-c)/2 for c in heights if c <= 2])
        if eta:
            for c in heights:
                ramp = min(1, max(0, (r+eta-c)/(2*eta)))
                assert ramp == (c <= r)
    print("PASS 361 relative thresholds")


def pins():
    base = "2ceab7367bc3dd79ec7c26d7ad9fa9b5a3629250"
    packet = "079339529779ab770110616d52090df86fe9531e"
    current = "c26ffd1ab7b04d2df1a0c359c62a289902d50b93"
    def git(*args):
        return subprocess.check_output(("git", *args), text=True).strip()
    root = Path(git("rev-parse", "--show-toplevel"))
    here = Path(__file__).resolve().parent
    links = sorted(set(re.findall(r"\]\((\.\./[^)]+)\)", (here/"README.md").read_text())))
    count = 0
    for f in links:
        rel = (here/f).resolve().relative_to(root)
        if f.startswith("../../"):
            ref = current if f.endswith("_dec26.md") else base
        else:
            ref = current if f.endswith("dot_integration_review_dec26.md") else packet
        pinned = git("rev-parse", "--verify", ref+":"+str(rel))
        assert git("rev-parse", "--verify", current+":"+str(rel)) == pinned, f
        count += 1
    print("PASS", count, "distinct pinned relative inputs at integration base")


if __name__ == "__main__":
    determinant()
    block_tests()
    kernel_top()
    prices()
    low_counts()
    pins()
