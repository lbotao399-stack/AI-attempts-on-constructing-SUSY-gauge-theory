"""Exact signed magnetic shifts on three complete four-dimensional lattices.

Run python3 -I -B check_winding.py. Every row of a monomial matrix is
stored as its column and its exponent of p = exp(-pi*i/N^2).  This is
the first charged line using angle and cartanPhase from the Cartan supplier
at (0,0), hence a positive upper entry gives q = p^2.  Exponent N^2 is
the AP factor -1. No complex approximations, reduced test lattices,
eigenvalue bounds or partition-function tests are used here.
"""
from array import array
from itertools import product


AXES = range(4)
FULL = ((0, 1, 1, 1), (-1, 0, 1, 1), (-1, -1, 0, 1), (-1, -1, -1, 0))
REDUCED = ((0, 1, 0, 1), (-1, 0, 1, 1), (0, -1, 0, 0), (-1, -1, 0, 0))
TRIANGLE = ((0, 1, 1, -1), (-1, 0, 0, 0), (-1, 0, 0, 1), (1, 0, -1, 0))


def require(ok, detail):
    if not ok:
        raise AssertionError(detail)


def lattice(n):
    """Row data for KSite.fullLabel at kOffset and reducedLabel at zero.

    Each positive edge ij contributes +2*x_i to the j hop and
    -2*N*x_j to the i hop exactly when x_i=N-1.  The +1 on hop 2 is
    alpha_2=pi/N through the factor exp(-i*alpha_2/N).
    """
    m = n*n
    full = [array("i") for _ in AXES]
    red = [array("i") for _ in AXES]
    image, phase = array("I"), array("i")
    for a, b, c, d in product(range(n), repeat=4):
        sa, sb, sc, sd = a == n-1, b == n-1, c == n-1, d == n-1
        full[0].append(sa * (m - 2*n*(b+c+d)))
        full[1].append(2*a + sb * (m - 2*n*(c+d)))
        full[2].append(2*(a+b) + sc * (m - 2*n*d) + 1)
        full[3].append(2*(a+b+c) + sd*m)
        red[0].append(sa * (m - 2*n*(b+d)))
        red[1].append(2*a + sb * (m - 2*n*(c+d)))
        red[2].append(2*b + sc*m)
        red[3].append(2*(a+b) + sd*m)
        # Independent sparse intertwiner X. The carry in b+c accounts
        # for both the AP sign and the upper-triangular winding seam.
        image.append(((a*n + (b+c) % n)*n + c)*n + d)
        phase.append(c*c + (b+c >= n)*(m - 2*n*(c+d)))
    return full, red, image, phase


def step(n, i, sign=1):
    """Column permutation x -> x+sign*e_i in lexicographic order."""
    stride = n**(3-i)
    delta = sign*stride
    edge = n-1 if sign == 1 else 0
    return array("I", (x+delta - (x//stride % n == edge)*n*delta for x in range(n**4)))


def weyl(n, name, steps, hops, flux):
    """Every ordered pair of distinct axes, including simultaneous wraps."""
    mod = 2*n*n
    for i, si in enumerate(steps):
        for j, sj in enumerate(steps):
            if i >= j:
                continue
            a, b = hops[i], hops[j]
            q, reverse = 2*flux[i][j], 2*flux[j][i]
            for x, (xi, xj) in enumerate(zip(si, sj)):
                ij, ji = a[x]+b[xi], b[x]+a[xj]
                if sj[xi] != si[xj] or (ij-ji-q) % mod or (ji-ij-reverse) % mod:
                    raise AssertionError((name, n, "Weyl", i, j, x))


def winding(n, name, steps, hops, flux, raw=None, offset=False):
    """One N-step cycle per orbit, with expected magnetic_cycle phase.

    Every cycle crosses an AP seam. On the sheared torus its base point
    has coordinates y=(a,b+c,c,d) in the reduced basis. The exponent for
    an N^2-step power is N times the cycle sum, independent of the start.
    """
    m = n*n
    sheared = raw is not None
    for i, (si, hi) in enumerate(zip(steps, hops)):
        ranges = [range(n)]*4
        ranges[i] = (0,)
        for a, b, c, d in product(*ranges):
            x = ((a*n+b)*n+c)*n+d
            y = (a, (b+c) % n if sheared else b, c, d)
            expected = m + 2*n*sum(y[j]*flux[j][i] for j in AXES)
            if offset and i == 2:
                expected += n
            phase, pos = 0, x
            for _ in range(n):
                phase += hi[pos]
                pos = si[pos]
            require(pos == x and (phase-expected) % (2*m) == 0,
                    (name, n, "one winding", i, x, phase, expected))
            require(n*phase % (2*m) == (m if offset and i == 2 else 0),
                    (name, n, "central power", i, x))
            if sheared and i == 2:
                # Deleting the +1 from each C entry leaves every curl
                # unchanged but gives minus identity instead of identity.
                pos, control = x, 0
                for _ in range(n):
                    control += raw[pos]
                    pos = si[pos]
                require(control == phase-n and n*control % (2*m) == m,
                        (n, "uncompensated control", x))


def intertwine(n, image, phase, steps, sheared_steps, red, sheared):
    """All entries of P_i X = X R_i for X[x,image[x]]=p^phase[x]."""
    mod = 2*n*n
    seen = bytearray(n**4)
    for y in image:
        if seen[y]:
            raise AssertionError((n, "noninjective intertwiner", y))
        seen[y] = 1
    require(all(seen), (n, "nonsurjective intertwiner"))
    for i in AXES:
        si, ri, pi = steps[i], red[i], sheared[i]
        for x, z in enumerate(sheared_steps[i]):
            y = image[x]
            if image[z] != si[y] or (pi[x]+phase[z]-phase[x]-ri[y]) % mod:
                raise AssertionError((n, "site intertwiner", i, x))


def signed_offset(n, steps, red):
    """KSiteEquiv.kOrder and SignedOffset.moveAlpha, in units pi/N."""
    # (1,2,-0,-3) has positive determinant.  Adjoint rows read the
    # conjugate of the coefficient at the predecessor, including its AP seam.
    alpha = (2, 3, 5, 7)
    moved = (3, 5, -2, -7)
    signed_steps, signed_hops = [], []
    for i, (j, sign) in enumerate(((1, 1), (2, 1), (0, -1), (3, -1))):
        sj = steps[j] if sign == 1 else step(n, j, -1)
        h = red[j]
        coeff = array("i")
        for x, z in enumerate(sj):
            origin = x if sign == 1 else z
            value = sign*(h[origin] + alpha[j])
            if value != sign*h[origin] + moved[i]:
                raise AssertionError((n, "signed offset", i, x))
            coeff.append(value)
        signed_steps.append(sj)
        signed_hops.append(coeff)
    weyl(n, "signed triangle", signed_steps, signed_hops, TRIANGLE)


def check(n):
    require(n >= 20 and n % 2 == 0, "even lattice at least 20")
    steps = [step(n, i) for i in AXES]
    full, red, image, phase = lattice(n)
    weyl(n, "full", steps, full, FULL)
    winding(n, "full", steps, full, FULL, offset=True)
    weyl(n, "reduced", steps, red, REDUCED)
    winding(n, "reduced", steps, red, REDUCED)
    # The product V^* C in row x reads both phases at x-e_1.
    prev = step(n, 1, -1)
    sheared_steps, sheared = steps.copy(), full.copy()
    sheared_steps[2] = array("I", (steps[2][z] for z in prev))
    sheared[2] = array("i", (full[2][z]-full[1][z] for z in prev))
    weyl(n, "sheared", sheared_steps, sheared, REDUCED)
    # Independent no-offset row formula for V^* C at x=(a,b,c,d).
    # The opposite ordering C V^* differs from V^* C by q even at a wrap.
    m = n*n
    raw = array("i")
    for x, (a, b, c, d) in enumerate(product(range(n), repeat=4)):
        v = (b-1) % n
        raw.append(2*v + (c == n-1)*(m-2*n*d) - (b == 0)*(m-2*n*(c+d)))
        opposite = full[2][x]-full[1][sheared_steps[2][x]]
        if raw[x]+1 != sheared[2][x] or (opposite-sheared[2][x]-2) % (2*m):
            raise AssertionError((n, "shear orientation", a, b, c, d))
    winding(n, "sheared", sheared_steps, sheared, REDUCED, raw=raw)
    intertwine(n, image, phase, steps, sheared_steps, red, sheared)
    signed_offset(n, steps, red)
    print(f"N={n} sites={n**4} ordered Weyl rows={48*n**4} "
          f"intertwined rows={4*n**4} uncompensated cycles={n**3} "
          "direction-2 central power corrected=I uncorrected=-I")


if __name__ == "__main__":
    for side in (20, 22, 24):
        check(side)
