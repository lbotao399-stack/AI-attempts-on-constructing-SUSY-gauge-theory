"""Exact envelope/threshold arithmetic and a separate Fourier diagnostic."""
from fractions import Fraction as Q
from itertools import combinations_with_replacement, product
from math import pi, sin, prod


def require(flag, what):
    if not flag:
        raise ArithmeticError(what)


def bounds():
    eps, small = Q(1, 60), Q(1, 240)
    cosine = Q(9999, 10000)
    require(1-small**2 >= cosine**2, "cosine")
    require(1/(16*cosine**2*(1+cosine)) <= Q(".0315"), "constant")
    require(6*small/2 <= Q(".0126"), "odd")
    require(6*eps/(4*(1-small)) <= Q(".0252"), "clover")
    require(24*small == Q(".1"), "corner sum")
    require(108*eps**2 < Q(".174")**2, "joint row")
    require(1-Q(".274") >= Q(".85")**2, "root lower")
    k = Q(".293")
    require(k*Q("1.85")**2 > 1, "polar multiplier")
    absorb = 1-Q(".0252") - (1+k/5)*Q(".0126")
    curvature = (1+k/5)*Q(".126")+12*k
    require(absorb >= Q(".961") and curvature <= Q("3.65"), "form")
    e = Q(27, 4)
    require(eps**2*48*e == Q(".3")**2, "two norm of B")
    require(Q(8, 3)*4*e < Q("8.49")**2, "spin coefficient")
    require(Q("8.49")+Q("3.65")*Q(".3") < Q(".961")*10, "potential two")
    require(4*eps+Q("3.65")*6*eps**2 < Q(".961")*Q(".08"), "potential sup")
    require(Q(10)*Q("2.45")/(8*Q("3.14"))+Q(".08")/4 < Q(".996"), "green form")
    require(28 < Q(".961")*Q(".004")*8000, "absorption")
    require(Q(".99")+Q(1, 200) < 1-Q(1, 256), "clipping")
    require(Q(168, 25) < e, "action")
    require(Q(".99")*3*Q(168, 25)/(Q(22, 7)**2) > 2+Q(1, 64), "price")
    require(Q(15, 16)*3*e/(Q("3.14")**2) < 2, "old price must fail")
    # Adding the two separate squared row bounds cannot prove absorption.
    separate = (1+k/5)*Q(".126")+18*k
    lower = (Q("8.48")+separate*Q(".3"))/absorb
    require(lower*Q("2.44")/(8*Q(22, 7))+Q(".075")/4 > 1, "separate rows")


def corners():
    count = 0
    for u in range(1, 401):
        # Exact rational circle parameter.
        x = Q(u, 192001)
        b, c = 2*x/(1+x*x), (1-x*x)/(1+x*x)
        require(b <= Q(1, 240) and b*b+c*c == 1, "angle")
        d = 4*b*c
        for k, z in enumerate((c, b, -c, -b)):
            loss = max(0, z*(1-z))
            require(loss <= Q(1, 240), "face norm")
            require(loss <= Q(".0021")*2*(1-z)+Q(".0315")*d*d, "Q")
            if k % 2:
                require(d/2 <= Q(".0042")*2*(1-z), "F")
            count += 1
    return count


def symbols():
    # Includes axes, corners and points close to zero. Supplementary floating check.
    grid = [0, .001, .003] + [k*pi/40 for k in range(1, 41)]
    count, upper = 0, 0
    for p in combinations_with_replacement(grid, 4):
        if not any(p):
            continue
        l = sum(4*sin(x/2)**2 for x in p)
        m = prod((sin(x/2)/(x/2))**2 if x else 1 for x in p)
        gap = 1/l-m/sum(x*x for x in p)
        require(-1e-8 <= gap <= .25, p)
        upper = max(gap, upper)
        count += 1
    return count, upper


def quotas():
    count = 0
    for m, j in product(range(1, 161), range(1, 129)):
        loss = 2*Q(1, 256*(m+1))*(m+1)
        require((2+Q(1, 64))*j-2*j-loss >= Q(1, 128), (m, j))
        count += 1
    return count


if __name__ == "__main__":
    bounds()
    tested, largest = symbols()
    print(f"PASS {corners()} exact corner cases, {quotas()} prices,"
          f" {tested} Fourier points, largest observed correction {largest:.9f}")
