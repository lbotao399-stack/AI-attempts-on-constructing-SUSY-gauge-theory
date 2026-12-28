"""P11 source binding and exact cofactor tests; standard-library CPU only.

Run from any directory. Sibling checks execute in isolated subprocesses.
Finite checks do not prove the note's analytic all-cutoff statements.
"""
from fractions import Fraction as F
from pathlib import Path
import hashlib
import json
import platform
import subprocess
import sys


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]


def eye(n):
    return [[F(i == j) for j in range(n)] for i in range(n)]


def trans(a):
    return [list(x) for x in zip(*a)]


def mul(a, b):
    bt = trans(b)
    return [[sum((x*y for x, y in zip(row, col)), F()) for col in bt]
            for row in a]


def add(a, b, sign=1):
    return [[x+sign*y for x, y in zip(ar, br)] for ar, br in zip(a, b)]


def scale(a, c):
    return [[c*x for x in row] for row in a]


def pf(a):
    if not a:
        return F(1)
    total = F()
    for j in range(1, len(a)):
        kept = [k for k in range(len(a)) if k not in (0, j)]
        minor = [[a[r][s] for s in kept] for r in kept]
        total += (-1 if j % 2 == 0 else 1)*a[0][j]*pf(minor)
    return total


def pf_cofactor(a):
    """Pf(a) a^{-1}, defined by complementary Pfaffians at every kernel."""
    n = len(a)
    k = [[F() for _ in range(n)] for _ in range(n)]
    for i in range(n):
        for j in range(i+1, n):
            kept = [r for r in range(n) if r not in (i, j)]
            minor = [[a[r][s] for s in kept] for r in kept]
            k[i][j] = (-1 if (i+j) % 2 else 1)*pf(minor)
            k[j][i] = -k[i][j]
    return k


def block_skew(values):
    n = 2*len(values)
    a = [[F() for _ in range(n)] for _ in range(n)]
    for j, s in enumerate(values):
        a[2*j][2*j+1], a[2*j+1][2*j] = s, -s
    return a


def block_scalar(values):
    a = eye(2*len(values))
    for j, s in enumerate(values):
        a[2*j][2*j] = a[2*j+1][2*j+1] = s
    return a


def product(values):
    r = F(1)
    for x in values:
        r *= x
    return r


def source_binding():
    manifest = json.loads((HERE/"shaoyang_p11_sources.json").read_text())
    result = []
    for item in manifest["sources"]:
        actual = hashlib.sha256((ROOT/item["path"]).read_bytes()).hexdigest()
        if actual != item["sha256"]:
            raise AssertionError("immutable source mismatch: "+item["path"])
        result.append({"path": item["path"], "sha256": actual})
    return manifest, result


def cofactor_checks():
    # A real orthogonal change mixes every basis pair. This is an auxiliary
    # skew-matrix algebra test, not an asserted physical Wilson subspace.
    vector = list(map(F, (1, 2, 2, 1, 0, 1)))
    norm2 = sum(x*x for x in vector)
    o = [[F(i == j)-2*vector[i]*vector[j]/norm2
          for j in range(6)] for i in range(6)]
    assert mul(o, trans(o)) == eye(6)
    c0 = block_skew([F(1)]*3)
    c = mul(mul(o, c0), trans(o))
    assert mul(c, trans(c)) == eye(6)
    assert pf(c) == -1  # orientation retained, not replaced by a square root
    g5 = mul(mul(o, block_scalar([F(1), F(-1), F(1)])), trans(o))
    assert mul(g5, g5) == eye(6)
    # These are actual samples of a symmetric smooth HE cutoff at b=1/2:
    # plateau, transition midpoint, and exterior, not a nonsmooth substitute.
    eta = {F(0): F(1), F(1, 8): F(1), F(1, 4): F(1),
           F(3, 8): F(1, 2), F(1, 2): F(0), F(3, 4): F(0)}
    cases = [(F(1, 8), F(3, 8), F(3, 4)),
             (F(-1, 8), F(3, 8), F(3, 4)),
             (F(0), F(3, 8), F(3, 4)),
             (F(0), F(0), F(3, 4)),
             (F(0), F(0), F(0))]
    records = []
    for values in cases:
        a = mul(mul(o, block_skew(values)), trans(o))
        d = mul(scale(c, F(-1)), a)
        p = pf(a)/pf(c)
        assert p == product(values)
        k = scale(mul(pf_cofactor(a), c), 1/pf(c))
        assert mul(d, k) == mul(k, d) == scale(eye(6), p)
        high_values = [F() if s == 0 else (1-eta[abs(s)])/s
                       for s in values]
        high = mul(mul(o, block_scalar(high_values)), trans(o))
        low = add(k, scale(high, p), -1)
        expected = [eta[abs(s)]*product(values[:j]+values[j+1:])
                    for j, s in enumerate(values)]
        assert low == mul(mul(o, block_scalar(expected)), trans(o))
        xi = max(eta[abs(s)]*product([abs(t) for k1, t in enumerate(values)
                                    if k1 != j])
                 for j, s in enumerate(values))
        assert xi == max(map(abs, expected))
        projection = mul(mul(o, block_scalar(
            [F(abs(s) <= F(1, 2)) for s in values])), trans(o))
        assert mul(projection, low) == low
        assert mul(mul(mul(low, g5), projection), g5) == low
        records.append({"signed_pair_values": list(map(str, values)),
                        "pfaffian_over_pfC": str(p), "Xi_b": str(xi),
                        "corank": 2*values.count(F())})
    assert records[2]["Xi_b"] == "9/32" and records[2]["pfaffian_over_pfC"] == "0"
    assert records[3]["Xi_b"] == "0"
    # A vanishing two-source cofactor does not erase a four-source minor.
    assert pf(block_skew([F(3, 4)])) == F(3, 4)
    # Positive-mass source-energy Cauchy, retaining sign(H) and gamma5.
    m = F(1, 16)
    singular = [F(1, 8), F(3, 8), F(3, 4)]
    qvalues = [m*eta[s]/s for s in singular]
    assert all(0 <= q <= 1 for q in qvalues)
    u = list(map(F, (1, -2, 0, 3, 1, 2)))
    v = list(map(F, (-1, 1, 2, 0, -2, 3)))
    qdiag = [q for q in qvalues for _ in range(2)]
    signh = [1, 1, -1, -1, 1, 1]
    gamma5 = [1, 1, -1, -1, 1, 1]
    pairing = sum(u[i]*signh[i]*qdiag[i]*gamma5[i]*v[i] for i in range(6))
    energy_u = sum(qdiag[i]*u[i]**2 for i in range(6))
    energy_v = sum(qdiag[i]*v[i]**2 for i in range(6))
    assert pairing**2 <= energy_u*energy_v
    return {"cases": records,
            "source_energy_cauchy_lhs_squared": str(pairing**2),
            "source_energy_cauchy_rhs": str(energy_u*energy_v),
            "negative_controls": {
                "dropping_cofactor_at_zero_pfaffian": "fails: Xi=9/32",
                "dropping_higher_saturation_at_corank4": "fails: four-source minor=3/4"},
            "scope": "exact auxiliary skew-matrix algebra; no physical corank-two claim"}


def inverse2(a):
    det = a[0][0]*a[1][1]-a[0][1]*a[1][0]
    return [[a[1][1]/det, -a[0][1]/det],
            [-a[1][0]/det, a[0][0]/det]]


def partition_response_algebra():
    # Nonnormal 2x2 accretive matrices check the ORDER of factors in (15a).
    # They are algebra tests, not a Wilson partition-function calculation.
    checks = []
    for m, a, c, t in [(F(1, 9), F(1, 2), F(3, 4), F(2, 5)),
                       (F(1, 2592), F(), F(1, 3), F(1, 7))]:
        d = [[m+a, t], [-t, m+c]]
        di = inverse2(d)
        real_di = scale(add(di, trans(di)), F(1, 2))
        mw = [[m+a, F()], [F(), m+c]]
        assert real_di == mul(mul(di, mw), trans(di))
        gram = mul(trans(d), d)
        inverse_gram = inverse2(gram)
        assert inverse_gram == mul(di, trans(di))
        psd = add(real_di, scale(inverse_gram, m), -1)
        assert psd[0][0] >= 0 and psd[1][1] >= 0
        assert psd[0][0]*psd[1][1]-psd[0][1]*psd[1][0] >= 0
        checks.append({"mass": str(m), "factor_order": "exact pass"})
    return checks


def main():
    manifest, sources = source_binding()
    children = {}
    for name in ("shaoyang_p11_trace_checks.py", "shaoyang_p11_mass_checks.py"):
        raw = subprocess.check_output([sys.executable, "-I", "-B", str(HERE/name)],
                                      text=True, cwd=ROOT)
        children[name] = json.loads(raw)
    scripts = ["shaoyang_p11_verify.py", "shaoyang_p11_trace_checks.py",
               "shaoyang_p11_mass_checks.py"]
    result = {
        "result": "PASS",
        "input_main": manifest["input_main"],
        "starting_pr_head": manifest["starting_pr_head"],
        "command": "python3 -I -B n1/research/team_20261124/e07/shaoyang_p11_verify.py",
        "runtime": {"python": platform.python_version(), "platform": platform.platform()},
        "source_hashes": sources,
        "script_hashes": {n: hashlib.sha256((HERE/n).read_bytes()).hexdigest() for n in scripts},
        "cofactor_checks": cofactor_checks(),
        "partition_response_algebra": partition_response_algebra(),
        "child_checks": children,
        "scope": "CPU finite checks. Analytic proofs, no gauge integration or GPU; no E07 completion.",
    }
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
