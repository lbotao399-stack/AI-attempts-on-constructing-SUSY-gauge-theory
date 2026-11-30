"""Exact polynomial recovery and early-time indistinguishability checks."""
from fractions import Fraction as F
from math import comb, prod


def short_polynomial(n, k, q):
    if not (1 <= k <= n and 0 < q < 1):
        raise ValueError("need 1 <= k <= n and 0 < q < 1")
    return [(-1)**(n-k-j)*comb(n, j)*comb(n-j-1, k-1)*q**(n-j)
            for j in range(n-k+1)]


def polynomial_check():
    tests = 0
    for n in range(1, 12):
        for k in range(1, n+1):
            for q in (F(1,8), F(1,4)):
                coeff = short_polynomial(n, k, q)
                assert sum(map(abs, coeff)) <= (1+2*q)**n
                for r in (F(0), q/3, q, 2*q, F(1), F(2), F(5)):
                    value = sum(c*r**j for j, c in enumerate(coeff))
                    exact = sum(comb(n,j)*q**j*(r-q)**(n-j) for j in range(k,n+1))
                    assert value == exact
                    if r >= q:
                        assert 0 <= r**n-value <= r**n
                    else:
                        assert abs(r**n-value) <= 2*(2*q)**n
                    tests += 1
    return tests


def thermal_pair(period, requested):
    # Include both neighbors of every requested centered derivative.
    t = period//3
    lags = sorted({s+j for s in requested for j in (-1,0,1)})
    assert 1 < min(lags) and max(lags) < t-1
    m = len(lags)
    q = F(2*m, 2*m+1)
    coeff = [F(1)]
    for lag in lags + [period-s for s in lags]:
        root = q**lag
        following = [F(0)]*(len(coeff)+1)
        for j, c in enumerate(coeff):
            following[j] -= root*c
            following[j+1] += c
        coeff = following
    ratios = [q**j/2 for j in range(len(coeff))]
    assert min(ratios) > F(1,8)
    def gram(u, spin, orientation):
        pairs = [(F(0), F(0)) for _ in range(2)]
        for r, c in zip(ratios, coeff, strict=True):
            for j in (0,1):
                shift = F(1,2)*orientation*spin*(-1)**j*c
                forward, backward = abs(c)+shift, abs(c)-shift
                assert min(forward, backward) > 0
                left,right = pairs[j]
                pairs[j] = left+forward*r**u, right+backward*r**(period-u)
        return tuple(a+b for a,b in pairs)
    def rows(u, orientation):
        spin_rows = []
        for spin in (1,-1):
            p = sum(gram(u,spin,orientation))
            before = gram(u-1,spin,orientation)
            after = gram(u+1,spin,orientation)
            e,b = ((v-w)/2 for v,w in zip(after,before,strict=True))
            spin_rows.append((p, e+b, e-b))
        (p,h,d),(p2,h2,d2) = spin_rows
        return (p-p2,p+p2,(h+d+h2+d2)/2,(h+d-h2-d2)/2,-d-d2,-d+d2)
    for u in requested:
        assert rows(u,-1) == rows(u,1)
    def ward(row):
        c1,c2,t1,t2,s1,s2 = row
        return s2*t1-s1*t2,c1*t2-c2*t1
    first, second = (ward(rows(t,i)) for i in (1,-1))
    assert first[0] == -second[0] != 0 and first[1] == second[1] > 0
    a = prod(abs(q**t-q**l)/(q**t+q**l) for l in lags+[period-s for s in lags])
    baseline = sum(abs(c)*r**t for r,c in zip(ratios,coeff,strict=True))
    signed = sum(c*r**t for r,c in zip(ratios,coeff,strict=True))
    assert abs(signed) == a*baseline
    return len(ratios)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable exact certificate assertions")
    print("Exact binomial polynomial and tail checks:", polynomial_check())
    for n, gaps in ((36,(3,)), (51,(3,7)), (60,(4,6))):
        print("Identical six-row measurements at", gaps, "and opposite later numerators:",
              n, "sheets,", thermal_pair(n,gaps), "spectral atoms")
