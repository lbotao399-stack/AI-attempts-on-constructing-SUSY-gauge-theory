"""Exact dyadic stress test of the scale separation, including both margins."""
from decimal import Decimal, localcontext, ROUND_CEILING
from fractions import Fraction as F


def require(ok, label):
    if not ok:
        raise SystemExit("FAIL " + label)


def main():
    # a=2^(-2r), rho=sqrt a, m=a*rho. Physical side 1.
    barrier = scale = 0
    with localcontext() as ctx:
        ctx.prec = 60
        for r in range(6, 201):
            n = 2**(2*r)
            rho = F(1, 2**r)
            a = F(1, n)
            m = a*rho
            require(0 < a*a <= m < 1 and a == rho*rho, "residual floor")
            require(m*m*n**4 == n, "extensive exponent")
            for relative in (F(0), F(1, 3), F(15,16)):
                exponent = 6*n**4*(m*m - (relative*m)**2)/199
                for power in (0, 1, 19, 512, 65536):
                    # log 2 < 1. This gives strict domination of every
                    # listed inverse power from r=20, in exact arithmetic.
                    if r >= 20:
                        require(exponent > power*2*r, "reference ratio obstruction")
                        barrier += 1
            for degree in (0, 2, 27, 255):
                # Synthetic coefficient cost n^degree and one power n^-1
                # of absolute accuracy. The margin is deliberately generous.
                slope = 8+degree
                z = F(6*n**4, n**slope)/m
                require(10*z < 1 and 14*z*n**degree < a, "logarithmic heat budget")
                low = F(6*n**4, n**(5+degree))/m
                require(14*low*n**degree > 1, "insufficient logarithmic slope")
                scale += 1
        # Geometric upper budget, after cancellation of n^3 against a^3.
        previous = None
        for r in (32, 64, 128, 256, 512, 1024):
            u = 11*2*r*Decimal(2).ln()
            depth = int((16*u).to_integral_value(rounding=ROUND_CEILING))+1
            require(16*u < depth <= 16*u+2, "time collar depth")
            charge = F(4*(depth+1),2**r)
            if previous is not None:
                require(charge < previous, "positive fractional gain")
            previous = charge
        require(previous < F(1,10**200), "late collar")
    print(f"PASS {barrier} barrier checks, {scale} logarithmic slopes and "
          "negative controls, 6 fractional-gain budgets")


if __name__ == "__main__":
    main()
