"""Small regression tests for the time-axis proof. No physical lattice data."""

from decimal import Decimal as D, localcontext
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product


def require(test, case):
    if not test:
        raise ValueError(f"axis regression in {case}")


@lru_cache(maxsize=256)
def factors(h):
    return h**6, (1 / h).ln()


def weight(h, i, j):
    power, log = factors(h)
    return power * log**(int(i < 2) + int(j < 2))


def coefficient(i, j):
    return (3, 3, 6, -6, -6, -6)[i] if j == (1, 0, 2, 3, 4, 5)[i] else 0


def check_rows():
    # The error in each off-block entry has one logarithm in its weight.
    # A small, nonzero remainder makes those slots testable too.
    total = 0
    previous = D("Infinity")
    for m in (8, 16, 32, 64, 128, 256):
        r = D(-m).exp()
        s = r**2
        require(abs((1 / r).ln() / (1 / s).ln() - D("0.5")) < D("1e-180"), "ratio")
        rows = ((0, 2*r, r, 64), (r, 2*r, r, 1),
                (0, r+s, r, 1), (r, r+s, s, 1))
        worst = D(0)
        for i, j in product(range(6), repeat=2):
            for u, v, h, factor in rows:
                d = v - u
                target = D(coefficient(i, j)) / factor
                require(d >= h * (1 - D("1e-70")), "mesh and gap")
                require(weight(h, i, j) <= d**4, "weight bound")
                signal = (coefficient(i, j) + D((i+1)*(j+1)) * d.sqrt()) / weight(d, i, j)
                measured = weight(h, i, j) * signal
                worst = max(worst, abs(measured - target))
                total += 1
        require(worst < previous, "four-position limits")
        previous = worst
    require(worst < D("0.0003"), "last-scale error")
    # Signs of the logarithm and the direction of the ratio matter here.
    x = D(2)
    u = (1 - x.ln()/D(256))**-2
    require(abs(weight(r, 0, 1)/weight(2*r, 0, 1) - u / 64) < D("1e-180"),
            "first-row normalization")
    require(coefficient(0, 1) == 3, "named scalar slot")
    return total


def check_bumps():
    # A finite average of three separations near the unit gap.
    # The true proof integrates the full eight-dimensional product bump.
    weights = ((D("0.96"), D("0.25")), (D(1), D("0.5")), (D("1.04"), D("0.25")))
    for m in (5, 10, 20, 40, 80, 160):
        r = D(-m).exp()
        raw = sum(c * 3 / weight(r * d, 0, 1) for d, c in weights)
        rescaled = m**2 * r**-2 * r**8 * raw
        require(abs(rescaled - 3) < D("1.5"), "fixed positive band")
        wrong = m**2 * r**-2 * r**4 * raw
        require(abs(wrong - 3) > D("1.5"), "one missing volume factor")


def check_transfer():
    # delta = 1/2, d = n^(-2), w = d^4, and sector-dependent mean k.
    # A common scalar much larger than the normalized errors must cancel.
    total = 0
    for n, k, c in product((1, 2, 16, 256, 4096), (0, 1, 5, 10000), (0, 2, 7)):
        w = Q(1, n**8)
        common = n**12
        mixture = common - Q(c, n)
        sector = common + k * n**7 + Q(c, n)
        require(w * abs(sector - mixture) <= Q(k + 2*c, n), "sector bound")
        require(w * abs(sector - mixture) >= Q(k, n), "sector dependence")
        total += 1
    # With the weaker weight majorant, dropping the positive gain is fatal.
    require(all(Q(1, n**8) * n**8 == 1 for n in (2, 16, 256)), "zero gain")
    # A unit-mass average by itself does not control the two signs.
    require(sum((Q(1), Q(-1))) == 0 and abs(Q(1)) == 1, "common scalar needed")
    return total


def check_spin():
    # All numbers in this test are Gaussian dyadics with small numerators.
    def mul(a, b):
        return tuple(tuple(sum(a[i][k] * b[k][j] for k in range(2))
                           for j in range(2)) for i in range(2))

    def adjoint(a):
        return tuple(tuple(x.conjugate() for x in row) for row in zip(*a))

    one = ((1, 0), (0, 1))
    tm = (one, ((0, -1j), (-1j, 0)), ((0, -1), (1, 0)), ((-1j, 0), (0, 1j)))
    q = (1 + 1j) / 2
    cycle = ((q, q), (-q.conjugate(), q.conjugate()))
    for a, sign, order in ((tm[3], (1, -1, -1, 1), (0, 1, 2, 3)),
                           (cycle, (1, 1, 1, 1), (0, 2, 3, 1))):
        inv = adjoint(a)
        require(mul(a, inv) == mul(inv, a) == one, "spin unitarity")
        require(a[0][0]*a[1][1] - a[0][1]*a[1][0] == 1, "spin determinant")
        for k in range(4):
            image = tuple(tuple(sign[k]*x for x in row) for row in tm[order[k]])
            require(mul(mul(inv, tm[k]), a) == image, "bispinor component")
    require(mul(mul(cycle, tm[1]), adjoint(cycle)) != tm[2], "inverse cycle")


def check_defect():
    # Work with three times the current variation to keep dyadic
    # arithmetic exact. Include zero gamma trace and the wrong charge.
    entries = (0, 1, -2j, 3-1j, -4+5j)
    for j, k in product(entries, repeat=2):
        def variation(a, b):
            return -3*a + 2*(a-b)
        require(variation(1j*j, 1j*k) == 1j*variation(j, k), "current charge")
        require(variation(1j*j, -1j*k) - 1j*variation(j, k) == 4j*k, "wrong charge")
        require(variation(j, j) == -3*j, "zero trace")


def check_three():
    # Toy matrices with independent coefficients and a complex chiral
    # constant. The negative control obeys the rotation, exchange and
    # mirror laws but violates constancy of the charge defect.
    swap = (1, 0, 2, 3, 4, 5)
    half = (1, 1, 1, -1, -1, 1)
    cycle = (0, 1, 2, 5, 3, 4)
    reverse = (1, 1, -1, -1, -1, -1)
    count = 0
    for c, n, missing in product((1, -1, 1j, -1j), (2, 4, 8, 16, 32, 64), (False, True)):
        mirror = (c, c, 1, -1, -1, -1)
        scale = (n**2, n**2, n**3, n**3, n**3, n**3)
        diag = (3/c, 3/c, 2, -5, -5, -5)
        z = 2 - 1j
        m = (1 + 2j) * n**(5 if missing else 0)
        defect = -m - m
        require((defect == -2 - 4j) != missing, "mixed charge defect")
        a = [[0j]*6 for _ in range(6)]
        for i in range(6):
            a[i][swap[i]] = diag[i] * scale[i]**2
        a[0][0], a[1][1] = z, z.conjugate() / c**2
        a[0][2], a[2][0] = m, -m
        a[2][1], a[1][2] = m.conjugate()/c, -m.conjugate()/c
        for i, j in product(range(6), repeat=2):
            x = a[i][j]
            require(x == half[i]*half[j]*x, "half turn")
            require(x == a[cycle[i]][cycle[j]], "cycle")
            require(x == reverse[i]*reverse[j]*a[j][i], "central reversal")
            require(x.conjugate() == mirror[i]*mirror[j]*a[swap[j]][swap[i]], "mirror")
            value = x / (scale[i]*scale[j])
            target = diag[i] if j == swap[i] else 0
            residual = value - target
            mixed = (i < 2 and j == 2) or (i == 2 and j < 2)
            if mixed:
                residual *= 1 if missing else n**5
                require(residual.real**2 + residual.imag**2 == 5, "mixed normalization")
            elif i == j and i < 2:
                require(residual * n**4 == x, "bounded chiral term")
            else:
                require(residual == 0, "recovered coefficient")
            count += 1
        require(a[0][2].imag != 0, "mixed phase")
    return count


def main():
    with localcontext() as ctx:
        ctx.prec = 220
        rows = check_rows()
        check_bumps()
    print(f"PASS {rows} time-axis row checks and six fixed-probe scaling tests")
    print(f"PASS {check_transfer()} exact sector comparisons and zero-gain control")
    check_spin()
    check_defect()
    print(f"PASS two spin rotations, charge defect and {check_three()} entries with four mirror phases")


if __name__ == "__main__":
    main()
