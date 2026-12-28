"""Finite coefficient, exponent and transport checks. No uniformity claims.

Python 3.13, SymPy 1.14 and NumPy 2.3.2 for the original spin convention.
"""
from fractions import Fraction as Q
from hashlib import sha1
from itertools import combinations, product
from pathlib import Path
import re
import runpy

from sympy import Matrix, zeros

HERE = Path(__file__).resolve().parent


def pin(path, expected):
    data = (HERE / path).read_bytes()
    if sha1(b"blob %d\0" % len(data)+data).hexdigest() != expected:
        raise AssertionError(path)


def helper(path, h):
    pin(path, h)
    return runpy.run_path(str(HERE / path))


ext = helper("check_overlap_local_pairs_dec28.py", "0c2e395cc971142912b9d05364e60e373cb9851d")
spin = helper("check_overlap_ward_physical_tests_dec28.py", "f734b1d8196552f442975e4510acea1569578e89")
check, counts = ext["check"], ext["COUNTS"]
add, mul, exp_even, scale = (ext[k] for k in ("add", "mul", "exp_even", "scale"))


def sources():
    for name, n, proof, receipt in (
        ("rows", 20, "2ec96b8f9eaacf4e85450352b81b3383e5bb5265",
         "879b4ac2da4c6834bbe9a47fd3a09bbef34c2ad5"),
        ("six", 18, "6935fe8d0bd0b785795ed6de11901e2427cea8b2",
         "230b9752ef2a6d91d9e72212d87446dabac801d3"),
    ):
        p = f"overlap_local_equation_{name}_dec28.md"
        r = f"local_equation_{name}_review_dec28.md"
        pin(p, proof)
        pin(r, receipt)
        check("reviewed", proof in (HERE / r).read_text())
        for f in (p, r):
            for link in re.findall(r"\]\(([\w./-]+\.md)\)", (HERE / f).read_text()):
                check("link", (HERE / link).is_file())
        inputs = re.findall(r"\]\(([\w./-]+\.md)\)\s+\*\*([a-f0-9]{40})\*\*",
                            (HERE / p).read_text())
        check("coverage", len(inputs) == len(set(inputs)) == n)
        for link, h in inputs:
            pin(link, h)
            check("input", True)


def assignments():
    # Two physical variables, six equation variables and two exterior
    # output coordinates. Direct terms have the actual remaining parity.
    # Subset-polynomial equality includes all simultaneous removals.
    for seed in range(17):
        def coeff(x):
            return (7*seed + seed*x + 3*x*x + x) % 11 - 5

        L = [{0: 1}, {0: 1}]
        P = [{}, {}]
        T = [{}, {}]
        for j, offset in enumerate((0, 1)):
            for n in range(4):
                for a in combinations(range(2, 8), n):
                    for z in (0, 256, 512, 768):
                        if (n+z.bit_count()) % 2 != 1:
                            continue
                        w = (1 << j) | sum(1 << i for i in a) | z
                        L[j][w] = coeff(w+offset)
                        if n == 1 and not z:
                            P[j][w] = coeff(w*3+1)
                        if n == 3 and not z:
                            T[j][w] = coeff(w*5-1)
        adj = exp_even({(1 << i) | (1 << z): coeff(2*i+z)
                        for i in range(2, 8) for z in (8, 9)})
        raw = mul(mul(L[0], L[1]), adj)
        sub = mul(exp_even(scale(add(*P), -1)), raw)
        rows = [add(L[i], scale(P[i], -1), scale(T[i], -1)) for i in range(2)]
        grouped = add(mul(rows[0], rows[1]), mul(T[0], rows[1]),
                      mul(rows[0], T[1]), mul(T[0], T[1]))
        restored = mul(grouped, adj)
        for w in range(1024):
            check("assignment", sub.get(w, 0) == restored.get(w, 0))
    for hits in range(4):
        signs = []
        for pick in combinations(range(3), hits):
            slots = {0: 1}
            for i in pick:
                slots = mul(slots, {(1 << i) | (8 << i): 1})
            for i in range(3):
                if i not in pick:
                    slots = mul(slots, {1 << i: 1})
            signs.append(slots[7 | sum(8 << i for i in pick)])
        check("cubic signs", signs == [[1], [1, -1, 1], [-1, 1, -1], [-1]][hits])


def exponents():
    for n, num, power, extra in [(1, 2, 3, 0), (2, 5, Q(7, 2), 2), (3, 8, 3, 3)]:
        price = Q(1-3*n, 2)
        check("input", price == -Q(num, 2))
        for i in range(33):
            s = Q(i, 32)
            at_cut = price+(4-power)*(1-s)
            check("subtree", at_cut == -extra-(s/2 if n == 2 else s))
            if n == 1:
                check("clover", at_cut-1 <= -1)
            for j in range(i+1):
                r = Q(j, 32)
                if n != 2:
                    check("even sum", at_cut+extra+4*r/6 <= 0)
                check("odd sum", (-Q(9, 10)*s*5 + Q(1, 2)*s+4*r)/6 <= 0)
    for p, q, J, other in product(range(9), repeat=4):
        fixed = -Q(5, 2)*(J+other)+4*other-Q(3, 2)*other-2*p-3*q
        gain = 0 if p else Q(2, 15)
        check("unobserved columns",
              fixed-gain == -Q(5, 2)*J-3*q-max(2*p, Q(2, 15)))
        check("projection error", -1-2*p-3*q <= -Q(2, 15))


def coordinates():
    C, pp, pm, ch, gam = (spin[k] for k in ("C", "pp", "pm", "ch", "gam"))
    basis = [C*pp, C*pm] + [C*g*ch for g in gam]
    pairs = list(combinations(range(4), 2))
    for op in basis:
        check("skew", op.T == -op)
    reads = Matrix(6, 6, lambda i, j: basis[j][pairs[i]])
    check("basis", reads.det() != 0)
    inverse = reads.inv()
    for i in range(6):
        u = Matrix.eye(6)[:, i]
        op = sum((v*B for v, B in zip(inverse*u, basis)), zeros(4))
        for j, pair in enumerate(pairs):
            check("reading", op[pair] == int(i == j))


def propagation():
    # Six field readings and three other coordinates. Each forward map
    # preserves the field column but is deliberately not block diagonal.
    for seed, depth in product(range(1, 6), range(2, 9)):
        D = Matrix.eye(9)[:, :6]
        P = D.T
        F = []
        for i in range(depth):
            J = Matrix.eye(9)
            for k in range(6):
                J[k, 6+(k+i) % 3] = k-2*i+seed
            j = i % 2
            J[j, 1-j] = seed+i
            J[6+j, 7+j] = 2*i-seed
            F.append(J)
        B = [(P*A*D).inv() for A in F]
        check("order matters", B[0]*B[1] != B[1]*B[0])
        q = [None]*(depth+1)
        q[depth] = Matrix([seed+i*i-3 for i in range(9)])
        z = [None]*depth
        for i in reversed(range(depth)):
            x = F[i]*q[i+1]
            z[i] = P*x
            q[i] = x-D*z[i]
            check("zero read", P*q[i] == zeros(6, 1))
        r = []
        for s in range(depth+1):
            v = zeros(6, 1)
            for i in range(s):
                term = z[i]
                for j in range(i, s):
                    term = B[j]*term
                v += term
            r.append(v)
        x = q[depth]-D*r[depth]
        for i in reversed(range(depth)):
            x = F[i]*x
            check("recursion", B[i].inv()*r[i+1] == r[i]+z[i])
            check("completed residual", x == q[i]-D*r[i])


if __name__ == "__main__":
    sources()
    assignments()
    exponents()
    coordinates()
    propagation()
    for key, n in sorted(counts.items()):
        print(key, n)
    print("PASS", sum(counts.values()), "finite checks")
