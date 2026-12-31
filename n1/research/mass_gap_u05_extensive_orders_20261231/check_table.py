"""Ordinary moments for a two-atom measure on actual commuting AP links.

For each field one can diagonalize on momenta and colors. The ordinary
source adds t I. The polynomial is the oriented square root of the
determinant, with one quadratic for each spin quartet. This example tests
normalization and all orders and makes no claim about the Haar average.
"""

from math import comb, factorial

from mpmath import mp


def require(ok, note):
    if not ok:
        raise SystemExit("FAIL " + str(note))


def mul(a, b):
    t = [mp.zero]*(len(a)+len(b)-1)
    for j, u in enumerate(a):
        for k, v in enumerate(b):
            t[j+k] += u*v
    return t


def quadratic(w, sine_sq, depth):
    energy = mp.sqrt(w*w+sine_sq)
    h = mp.one
    if depth:
        z = 1-energy**2/256
        factor = mp.one
        for j in reversed(range(1, depth)):
            factor = 1+z*(2*j-1)/(2*j)*factor
        h = factor*energy/16
        if depth <= 512:
            alt = mp.fsum(mp.mpf(comb(2*r, r))*z**r/4**r for r in range(depth))
            require(abs(factor-alt) < mp.mpf("1e-114"), "central binomial coefficients")
        require(0 < h <= 1+mp.mpf("1e-112"), "finite sign")
        require(abs(1-h)/2 <= 256*mp.power(mp.mpf(1023)/1024, depth)+mp.mpf("1e-112"),
                "tail")
    s = (1+h*w/energy)/2
    return [s*s+h*h*sine_sq/(4*energy**2), 2*s, 1]


def polynomials(depth):
    # At n=2 ordinary AP momenta have cos=0 in each direction.
    # The two charged adjoint colors see a shift of plus or minus pi/2
    # in every direction in the second field, leaving only 0 or pi.
    a = [mp.one]
    regular = quadratic(3, 4, depth)
    for _ in range(16):
        a = mul(a, regular)
    flat, toron = a, a
    for j in range(5):
        q = quadratic(2*j-1, 0, depth)
        for _ in range(2*comb(4, j)):
            flat = mul(flat, regular)
            toron = mul(toron, q)
    require(len(toron) == len(flat) == 97, "full degree")
    for q in (flat, toron):
        require(min(q) >= 0 and q[-1] == 1, "monic positive coefficients")
    if not depth:
        require(toron[:4] == [0]*4 and toron[4] > 0, "eight zero modes")
    elif depth <= 8192:
        require(toron[0] > 0, "short cut lifts toron")
    return flat, toron


def mixed(pair, odds):
    a, b = pair
    den = a[0]+odds*b[0]
    require(den > 0, "normalization")
    return [factorial(j)*(x+odds*y)/den for j, (x, y) in enumerate(zip(a, b))]


def main():
    mp.dps = 125
    exact = polynomials(None)
    cuts = [polynomials(d) for d in (1, 16, 128, 512, 2048, 8192, 32000)]
    for odds in (1, 7, 10**8):
        a = mixed(exact, odds)
        rows = [mixed(t, odds) for t in cuts]
        errors = [max(abs(x/y-1) for x, y in zip(row, a)) for row in rows]
        require(errors[0] > 1 and errors[-1] < mp.mpf("1e-45"), "max relative error")
        # A small relative error need not give a unit absolute moment error.
        require(max(abs(x-y) for x, y in zip(rows[-1], a)) > 1, "absolute control")
        require(all(r[0] == 1 for r in rows), "normalized zeroth order")
        require(a[96] == factorial(96)*(1+odds)/exact[0][0], "full moment")
        wrong = factorial(4)*exact[0][4]/exact[0][0]
        require(abs(wrong/a[4]-1) > mp.mpf("1e-10"), "omit the singular sector")
    # The formal depth is much more conservative than the sample cuts.
    # Check its scalar tail budget directly in log space.
    count = 0
    for n in (2, 4, 8, 32, 1024):
        for length in (1, 2, 17):
            for ell in (0, 1, 10000):
                scale = n*length
                exponent = 98*n**4+ell+2
                depth = int(mp.ceil(1024*(mp.log(256)+exponent*mp.log(scale))))
                require(mp.log(256)+depth*mp.log(mp.mpf(1023)/1024) <=
                        -exponent*mp.log(scale), "all moment budget")
                count += 1
    print("PASS 2 AP sectors, 3 mixtures, 7 cuts, 97 orders and", count, "budgets")


if __name__ == "__main__":
    main()
