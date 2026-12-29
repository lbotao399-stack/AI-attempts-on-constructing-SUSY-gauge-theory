"""Exact exponents after stripping constants, before the indicated delays."""
from fractions import Fraction as Q


def main():
    n = 0

    def need(name, ok):
        nonlocal n
        if not ok:
            raise ValueError(name)
        n += 1

    e = Q(1, 10**9)
    z = Q(1, 10**7)
    alpha = 3-2*e
    lam = 3-e
    p = alpha/2
    d0 = Q(1, 10)
    ds = Q(1, 20)
    half = Q(1, 2)
    margin = Q(7, 100)
    need("sites", lam > alpha > Q(12, 5))
    need("isolated cap mass", 1-d0*alpha > Q(7, 10))
    need("isolated cap row", Q(21, 10)-d0*alpha > Q(9, 5))
    need("Fourier lengths", alpha/32-2*e > Q(1, 16))
    need("Fourier separation", half-Q(3, 32)-2*e > Q(1, 16))
    need("free stretches", ds > Q(1, 10**6)+Q(1, 100))
    need("lower degrees", z < Q(1, 10**6))
    need("slot cost", Q(13, 100)+half*e < Q(1, 4))
    need("segment budget", Q(400, 32) > 8+Q(3, 2))
    prices = (half-2*d0, half-2*ds, p*d0-Q(3, 2)*ds,
              half-2+Q(5, 2)-4*ds, Q(2, 5))
    need("endpoint prices", prices == (Q(3, 10), Q(2, 5),
         Q(3, 40)-e/10, Q(4, 5), Q(2, 5)))
    for i, price in enumerate(prices):
        need("one or two slots", price > margin*(1+int(i == 3)))
    need("power losses", margin-8*z > Q(1, 100))
    need("tail", Q(9, 10)*z > e)
    need("local one", 4-Q(6, 5) == Q(14, 5))
    need("gauge scalar", 4-2*Q(6, 5) == Q(8, 5))
    need("mixed gauge scalar", 4-1-Q(6, 5) == Q(9, 5))
    need("mixed local scalar", 4-1-2*Q(3, 5) == Q(9, 5))
    need("incident pair", 3-2*Q(3, 5) == Q(9, 5))
    need("incident paths", -1+Q(24, 5)-4*ds > Q(17, 5))
    need("volume", Q(1, 60)-Q(1, 1000) > Q(1, 100))
    need("mass restoration", half-Q(1, 3) == Q(1, 6))
    need("mass remainder", Q(14, 10)+Q(1, 25) == Q(36, 25))
    for l in (3, 9, 27, 81):
        x = Q(1, l**4)
        # Tight instance of the affine recurrence, using a fixed worst increment.
        for w in (1, 9):
            D = w
            for b in (Q(1, 10), Q(101, 7)):
                D = w
                for j in range(32):
                    need("vacuum pressure", D == w*x**j + (1-x**j)*x*b/(1-x))
                    need("upper pressure", D <= w*x**j + x*b/(1-x))
                    D = x*(D+b)
    for k in range(1, 101):
        for f in range(0, k+1):
            # f singleton labels left before the first collision.
            need("restored site powers", k*(lam-alpha)+f*(1-d0*alpha)
                 >= k*e + f*Q(7, 10))
    print("PASS rational exponents and pressure checks", n)


if __name__ == "__main__":
    main()
