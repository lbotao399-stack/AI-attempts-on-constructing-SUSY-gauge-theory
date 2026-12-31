"""Finite label closure, period-dependent cutoffs and order of the two limits."""
from fractions import Fraction as Q
from itertools import combinations
from random import Random


def require(x, why):
    if not x:
        raise SystemExit("FAIL " + why)


def theta(a, v):
    # A generator is a block number, parity, exterior basis index and phase i^p.
    # On odd blocks the signed permutations are Clifford generators. The even
    # block has four ordinary bit flips. Conjugation negates the phase index.
    m, odd, bits, p = v
    neg = odd*((bits & ((1 << a)-1)).bit_count() % 2)
    return m, odd, bits ^ (1 << a), (2*neg-p) % 4


def parity(v):
    m, odd, bits, p = v
    return m, odd, bits, (p+2*odd) % 4


def closure(alphabet):
    result = set(alphabet)
    stack = list(result)
    while stack:
        v = stack.pop()
        for x in [parity(v)]+[theta(a, v) for a in range(4)]:
            if x not in result:
                result.add(x)
                stack.append(x)
    return result


def letters():
    rng = Random(7714)
    checks = total = 0
    for size in range(17):
        alphabet = {(rng.randrange(1, 23), rng.randrange(2), rng.randrange(16), rng.randrange(4))
                    for _ in range(size)}
        big = closure(alphabet)
        require(len(big) <= 32*len(alphabet) and alphabet <= big, "finite generator expansion")
        require(closure(big) == big, "idempotent closure")
        for v in big:
            require(parity(parity(v)) == v, "parity")
            for a in range(4):
                require(theta(a, theta(a, v)) == v, "involution")
                require(theta(a, parity(v)) == parity(theta(a, v)), "parity commutes")
            for a, b in combinations(range(4), 2):
                require(theta(a, theta(b, v)) == parity(theta(b, theta(a, v))), "Clifford relation")
                checks += 1
        total += len(big)
    return total, checks


def tails():
    rng = Random(59478)
    period_tests = fixed = bad_uniform = bad_diagonal = chords = 0
    # A diagonal form on a countable collection. Its period limit gives
    # positive unit norm to the first i blocks and negative norm to later ones.
    # The cutoff error depends on i and destroys diagonal convergence.
    def value(i, n, m):
        return (1 if m <= i else -1) - Q(3*i*i, n)

    for i in range(1, 38):
        require(value(i, 4*i**3, i+1) < 0, "no simultaneous alphabet threshold")
        bad_uniform += 1
        require(value(i, i, 1) < 0, "the diagonal does not represent the iterated limit")
        bad_diagonal += 1
        for _ in range(15):
            a = {rng.randrange(1, i+1) for _ in range(6)}
            c = {m: rng.randrange(-3, 4) for m in a}
            norm2 = sum(x*x for x in c.values())
            tolerance = Q(1, i+1)
            n0 = 3*i*i*(i+1)*max(1, norm2)+1
            for n in [n0, n0+10, 2*n0]:
                result = sum(x*x*value(i, n, m) for m, x in c.items())
                require(abs(result-norm2) < tolerance, "fixed finite family")
                period_tests += 1
            fixed += 1
        # On a fixed mesh a vanishing chord error is enough. Moving the
        # endpoint with the cutoff can absorb the entire gain.
        jmax = 2*i
        e = Q(1, jmax**2)
        diag = [e*j*(jmax-j) for j in range(jmax+1)]
        require(diag[0] == diag[-1] == 0 and diag[i] == Q(1, 4), "moving endpoint")
        for j in range(1, jmax):
            require(2*diag[j]-diag[j-1]-diag[j+1] == 2*e, "discrete curvature")
            chords += 1
        for n in (2*jmax**3+1, 4*jmax**3+1):
            require(Q(2*jmax**2, n) < Q(1, jmax), "mesh first")
    return fixed, period_tests, bad_uniform, bad_diagonal, chords


if __name__ == "__main__":
    a, b = letters()
    c, d, e, f, g = tails()
    print(f"PASS {a} generated letters, {b} reflection relations, {c} finite families, "
          f"{d} cutoff checks, {e} uniform and {f} diagonal failures, {g} exact chords")
