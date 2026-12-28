"""Issue 305. Li Botao, operator. OpenAI Codex GPT-6 /root.

Finite checks of overlap_ward_physical_tests_dec28.md and its inputs.
Run with Python 3.13, SymPy 1.14 and NumPy 2.3. With the original #1070
commit in the local Git database, add --require-comparisons. No network.
"""
import argparse
from hashlib import sha1
from itertools import combinations
from math import prod
from pathlib import Path
import re
import runpy
import subprocess

import sympy as sy
from sympy import Matrix, Rational as Q, I, eye, zeros
from sympy.physics.matrices import msigma

HERE = Path(__file__).resolve().parent
COMPARISON = "5d06dd7e63258df4cd525021572390098ae1f384"
FILES = ("cubic_integral", "mass_symbol", "mass_response", "mass_transfer",
         "mass_retained", "physical_tests")


def check(x, reason):
    if not x:
        raise ArithmeticError(reason)


def pins(required):
    pattern = re.compile(r"^\* \[[^\n]+\]\(([^)]+)\)\n  \*\*([a-f0-9]{40})\*\*", re.M)
    remote = "https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/"
    have = subprocess.run(["git", "cat-file", "-e", COMPARISON + "^{commit}"],
                          cwd=HERE, capture_output=True).returncode == 0
    check(have or not required, "missing comparison commit")
    n = m = 0
    for name in FILES:
        page = (HERE / f"overlap_ward_{name}_dec28.md").read_text()
        entries = pattern.findall(page)
        check(len(entries) == page.count("\n* [") and entries, name)
        entries += re.findall(r"\[[^\n]+\]\((https://[^)]+/blob/[^)]+)\),\nblob \*\*([a-f0-9]{40})\*\*", page)
        for path, oid in entries:
            if path.startswith(remote):
                commit, file = path[len(remote):].split("/", 1)
                check(commit == COMPARISON and file.startswith("n1/research/"), path)
                m += 1
                if not have:
                    continue
                data = subprocess.check_output(["git", "cat-file", "blob", commit + ":" + file],
                                               cwd=HERE)
            else:
                data = (HERE / path).read_bytes()
                n += 1
            header = f"blob {len(data)}\0".encode()
            check(sha1(header + data).hexdigest() == oid, path)
    print(n, "local pins,", m, "comparison pins", "checked" if have else "unavailable")


E4 = eye(4)
pm = sy.diag(0, 0, 1, 1)
pp = E4 - pm
ch = pp - pm
ep = Matrix([[0, 1], [-1, 0]])
C = sy.diag(-ep, ep)
sig = [-I*msigma(j) for j in [1, 2, 3]] + [eye(2)]
gam = [zeros(2).row_join(s).col_join(s.H.row_join(zeros(2))) for s in sig]


def clean(A):
    return A.applyfunc(sy.expand)


def sign_blocks(diag, H):
    # Jets of the sign of an upper triangular block matrix. Determine the
    # unknown S_ij using S^2 = 1 and HS = SH at each superdiagonal.
    n = len(diag)
    S = {}
    for j, r in enumerate(diag):
        S[j, j] = H[j, j]/r
        check(clean(S[j, j]**2) == E4, "free sign")
    for distance in range(1, n):
        for j in range(distance, n):
            i = j-distance
            b = S[i, i]*H[i, j] - H[i, j]*S[j, j]
            a = zeros(4)
            for k in range(i+1, j):
                a -= S[i, k]*S[k, j]
                b += S[i, k]*H[k, j] - H[i, k]*S[k, j]
            S[i, j] = clean(S[i, i]*clean(b+diag[j]*a)/(diag[i]+diag[j]))
            check(clean(sum((S[i, k]*S[k, j] for k in range(i, j+1)), zeros(4))) == zeros(4),
                  "sign not involutive")
            check(clean(sum((H[i, k]*S[k, j] - S[i, k]*H[k, j]
                             for k in range(i, j+1)), zeros(4))) == zeros(4),
                  "commutator")
    return {k: clean(ch*v/2) for k, v in S.items()}


def diagram(q, s, E, mass):
    # Full nonzero momentum, including temporal component. Carry the clover
    # half cosine on the base vertex in each diagram. At order two a
    # same-link derivative has weight 1/2 per ordered color product.
    r = range(4)
    a = [1-x for x in q]
    h = [(1+x)/2 for x in q]
    m = sum(a)-1
    check(all(x*x+y*y == 1 for x, y in zip(q, s)), "phase")
    slash = sum((x*y for x, y in zip(s, gam)), zeros(4))
    H = ch*(m*E4+I*slash)
    Hm = ch*(m*E4-I*slash)
    Dinv = clean(((E4+ch*Hm/E)/2).inv())
    J = [ch*(h[t]*gam[t]-I*s[t]*E4/2) for t in r]
    V = [ch*(q[t]*gam[t]-I*s[t]*E4) for t in r]
    mu0 = [sign_blocks([1, E], {(0, 0): -ch, (0, 1): v, (1, 1): H})[0, 1] for v in J]
    t = x = sy.Integer(0)
    for mu in r:
        F = I*(slash*gam[mu]-s[mu]*E4)
        out = sign_blocks([E, 1], {(0, 0): Hm, (1, 1): -ch,
                           (0, 1): ch*(h[mu]*gam[mu]+I*s[mu]*E4/2)})[0, 1]
        B = clean(Dinv*out)[2:, 2:]
        for nu in r:
            def mark(D):
                return clean(sig[nu].T*ep*(C*D*(-C)*F.T)[2:, :2].T)

            same = ch*(-h[mu]*E4+I*s[mu]*gam[mu]/2)/2 if mu == nu else zeros(4)
            D = sign_blocks([1, E, E], {(0, 0): -ch, (1, 1): H, (2, 2): H,
                             (0, 1): J[mu], (1, 2): V[nu], (0, 2): same})
            check(D[0, 1] == mu0[mu], "first order")
            tad = 4*mark(D[0, 2])
            ex = 4*(mark(D[1, 2])+mark(mu0[nu]).T)*B
            t += sy.trace(-ep*(tad-tad.T))/2
            x += sy.trace(-ep*(ex-ex.T))/2
    A, U, T, P = [sum(prod(z) for z in combinations(a, d)) for d in [1, 2, 3, 4]]
    value = mass(A, U, T, P, E)/(E**2*(E+1)**2*A*(E+m))
    check(sy.expand(t+x) == 2*A*value, "ordered vertices against polynomial")
    print("two superdiagonals, tadpole and exchange over X", sy.expand(t)/(2*A), sy.expand(x)/(2*A))


def transfer():
    # Noncommuting down/up transport. The inverse of a product acts
    # in reverse order. Keep the degree-three and residual blocks coupled.
    for n in [1, 2, 5, 8, 12]:
        L = [Matrix([[j+2, -1], [1, 0]])/(j+1) for j in range(n)]
        T = [L[j].inv().row_join(Matrix([[j+1, -1], [-3, 4]]))
             .col_join(zeros(2).row_join(Matrix([[0, -1], [1, j+2]])/3))
             for j in range(n)]
        def up(j, k):
            return prod(reversed(L[k:j]), start=eye(2))
        raw = Matrix([2, -7, 3, 1])
        remainder = [None]*n+[raw[2:, :]]
        z = [None]*n
        for j in reversed(range(n)):
            y = T[j]*zeros(2, 1).col_join(remainder[j+1])
            z[j], remainder[j] = y[:2, :], y[2:, :]
        def correction(j):
            return sum((up(j, k)*z[k] for k in range(j)), zeros(2, 1))
        w = raw[:2, :]+correction(n)
        mark = raw-w.col_join(zeros(2, 1))
        for j in reversed(range(n+1)):
            check(mark == (-correction(j)).col_join(remainder[j]), "transport")
            if j:
                mark = T[j-1]*mark
        # Two-evaluation identity, including an arbitrary local part.
        P = [Q(i-n, i+3) for i in range(n+1)]
        J = [Q(2*i+1, i+7) for i in range(n+1)]
        beta = Q(n+100)
        alpha = [P[j+1]-P[j]+J[j+1]-J[j] for j in range(n)]
        b = [(sum(alpha[j:])-J[-1])/beta for j in range(n+1)]
        for j in range(n):
            check(beta*b[j] == -P[j]-J[j], "telescoping")
            check(b[j] == b[j+1]+alpha[j]/beta, "induced mass")
    # A scalar in the logarithm factors from the connected response.
    s, r, w, joint = sy.symbols("s r w joint")
    check(sy.expand((joint+s*w)-(s+r)*w) == joint-r*w, "scalar cancellation")
    print("ordered transfer, regenerated corrections, disconnected subtraction")


def normalizations():
    # The remaining two odd slots use the opposite sign to their source word.
    for drop in range(3):
        signs = (-1)**drop, (-1)**(2-drop)
        check(-signs[0]*I**2 == signs[1], "source order")
    for i, g in enumerate(gam):
        check(C*g == -g.T*C and g*pm*g == pp, "charge or chirality")
        for j, k in enumerate(gam):
            check(g*k+k*g == 2*int(i == j)*E4, "Clifford")
        # Unit test on the minus mass with the three adjoint colors.
        residue = -(-2*I*g)*pm*(-2*I*g)
        check(3*sy.trace(pp*residue)/24 == 3*sy.trace(pm)/6 == 1, "soft test")
        check(pm*(-C)*pp == zeros(4), "plus trace in the wrong slot")
    for j in range(3):
        k, l = (j+1)%3, (j+2)%3
        check((gam[3]*gam[j])[:2, :2] == (gam[k]*gam[l])[:2, :2] == -sig[j],
              "clover sign")
    Z = Matrix([[3+I, 1], [I, 2-I]])
    A = Matrix([[3, 1-I], [I, 2]])
    G = A.H*A
    m = Matrix([0, 1])
    v = Z.inv()*m
    check(G.det() != 0 and sy.simplify((v.H*G*v)[0]).is_positive, "detector")
    d, beta, integral = sy.symbols("d beta integral", positive=True)
    coeff = d/2*4*integral/beta
    check(sy.simplify((Z/beta).inv()*m*coeff.subs(d, Q(1, 2)) - v*integral)
          == zeros(2, 1), "unit coordinates and multiplier")
    x, y, a, u, v = sy.symbols("x y a u v")
    check(sy.expand((x+a*u)**2*(y+a*v)).coeff(a, 3) == u**2*v, "profile jet")
    check(I**(-3)*I == -1, "Fourier derivative")
    check(tuple(-3*x for x in (1616219, 1616204)) == (-4848657, -4848612), "orientation")
    # The subtraction of a direct hit plus both derivative terms.
    f, g, row, current = sy.symbols("f g row current")
    for d in [-1, 0, 1]:
        bump = lambda j: int(abs(j) <= 2)
        change = -bump(d)*row+current*(bump(d-1)*f-bump(d+1)*g-bump(d)*(f-g))
        check(sy.expand(row+change) == 0, "central derivative")
    print("chirality, unit residue, projection, calibration, jet and incidence")


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--require-comparisons", action="store_true")
    pins(parser.parse_args().require_comparisons)
    normalizations()
    transfer()
    mass = runpy.run_path(str(HERE / "check_overlap_ward_mass_symbol_dec28.py"))["mass"]
    diagram([Q(0), -Q(15, 17), -Q(7, 25), Q(21, 29)],
            [Q(1), -Q(8, 17), Q(24, 25), -Q(20, 29)], Q(19, 5), mass)
    diagram([Q(4, 5), Q(3, 5), Q(3, 5), -Q(3, 5)],
            [-Q(3, 5), Q(4, 5), -Q(4, 5), Q(4, 5)], Q(11, 5), mass)


if __name__ == "__main__":
    main()
