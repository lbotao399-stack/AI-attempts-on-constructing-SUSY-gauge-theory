"""Exact arithmetic controls for the order quantifiers.

A synthetic contact polynomial can pass every fixed-order and extensive
test yet fail the intermediate one. These examples are not SU(2)
counterexamples. They use only a positive, finite, even mass polynomial.
"""

from math import comb, isqrt


def require(ok, note):
    if not ok:
        raise SystemExit("FAIL " + str(note))


def capped(p, k):
    return min(p, 2**(k+1))


def control(k):
    n = 2**k
    v = n**4
    p = 6*v
    # Z(m) = 1 + n^(n^2) m^n.  Its zeros have modulus n^(-n).
    # With the ordinary insertion the polynomial is
    # (1+t)^p + n^(n^2) t^n (1+t)^(p-n).
    require(p <= n**7, "slot budget")
    require(n*n < 19*v, "global volume allowance")
    require(capped(p, k-1) == n and n < v, "dyadic spike")
    require(v//n == n**3 and v//n**2 == n**2, "orders compared to volume")
    # At d<n only the binomial coefficient remains. At d>=n^2 the
    # second term costs at most n^d times p^d, so the sum costs n^(9d).
    for m in (1, 2, 3, 4, n, n*n):
        require(m*n*n <= v and 9 <= 19*m, "extensive band")
    for d in (0, 1, 2, 3, 5, 7, 16, n-1):
        if d < n and d <= 256:
            require(comb(p, d) <= n**(7*d), "below spike")
    for b in range(min(n, 41)):
        require(n*n > b*n, "spike exceeds every fixed exponent eventually")
    for j in range(1, p.bit_length()+1):
        d = capped(p, j-1)
        require(d <= p and d % 2 == 0, "even capped test order")
        require(d <= capped(p, j) <= 2*d, "successor")
    require(capped(p, p.bit_length()-1) == p, "endpoint")
    if k <= 3:
        # Check actual coefficients above, below and at the spike.
        for j in [1, 2, n-1, n, n+1, n*n, v, p]:
            h = comb(p, j)
            if j >= n:
                h += n**(n*n)*comb(p-n, j-n)
            if j < n:
                require(h <= n**(7*j), "fixed order")
            if j == n:
                require(h > n**((n-1)*j), "spike")
            if j >= n*n:
                require(h <= n**(9*j), "large order")


def main():
    for k in range(1, 65):
        control(k)
    # Fill in the gaps in an escaping subsequence with floor(log2 n).
    # A deliberately nonmonotone path still diverges, and its volume
    # fraction still goes to zero. A constant fill violates divergence.
    bad, default, path = {}, {}, {}
    for b in range(1, 65):
        cutoff = 5*b*b
        bad[cutoff] = b.bit_length()
    for n in range(2, 5*64*64+1):
        default[n] = n.bit_length()-1
        path[n] = bad.get(n, default[n])
        require(path[n] >= min(default[n], isqrt(n//5).bit_length()), "escape")
        require(2**(path[n]+1) <= 2*n, "thin fill")
    require(sum(path[n] < path[n-1] for n in range(3, max(path)+1)) > 0,
            "nonmonotone control")
    require(bad.get(max(path)-1, 0) == 0 and path[max(path)-1] > 0,
            "constant fill control")
    print("PASS 64 synthetic spikes, extensive tests, caps and diagonal fill")


if __name__ == "__main__":
    main()
