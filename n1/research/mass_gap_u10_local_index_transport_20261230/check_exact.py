"""Independent rational checks of the weighted transfer and its failure modes."""

from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, product
from math import prod
from random import Random

counts = Counter()
rnd = Random(913412)


def check(ok, name):
    if not ok:
        raise AssertionError(name)
    counts[name] += 1


def draw():
    return Q(rnd.randint(-12, 12), rnd.choice((3, 5, 7, 11)))


def vector(n):
    return [draw() for _ in range(n)]


def weights(n):
    return [Q(rnd.randrange(9), 8) for _ in range(n)]


def dot(x, y):
    return sum((a*b for a, b in zip(x, y, strict=True)), Q(0))


def times(x, y):
    return [a*b for a, b in zip(x, y, strict=True)]


def minus(x, y):
    return [a-b for a, b in zip(x, y, strict=True)]


def transpose(a):
    return list(zip(*a, strict=True))


def mv(a, v):
    return [dot(row, v) for row in a]


def mm(a, b):
    return [mv(transpose(b), row) for row in a]


def eye(n):
    return [[Q(i == j) for j in range(n)] for i in range(n)]


def inv(a):
    n = len(a)
    t = [list(row)+col for row, col in zip(a, eye(n), strict=True)]
    for i in range(n):
        # All matrices inverted here are positive definite.
        pivot = t[i][i]
        check(pivot > 0, "positive pivot")
        t[i] = [z/pivot for z in t[i]]
        for j in range(n):
            if j != i:
                t[j] = minus(t[j], [t[j][i]*z for z in t[i]])
    result = [row[n:] for row in t]
    check(mm(a, result) == eye(n), "explicit inverse")
    return result


def comm(a, w, s, v):
    left = times(w, mv(a, v))
    right = mv(a, times(s, v))
    c = minus(left, right)
    for i, row in enumerate(a):
        direct = sum(x*(w[i]-y)*z for x, y, z in zip(row, s, v, strict=True))
        check(c[i] == direct, "commutator entries")
        bound = max([abs(w[i]-y) for x, y in zip(row, s, strict=True) if x] + [0])
        check(abs(c[i]) <= bound * sum(map(abs, row)) * max(map(abs, v)), "absolute row price")
    return c


def localized(T, N, u, v, e, w, s, t):
    tv, nv, sv = mv(T, v), mv(N, v), times(s, v)
    # Total of the six signed rows minus the weighted action difference.
    h = -dot(times(w, u), tv) + dot(tv, times(w, tv))/2
    h += dot(sv, e) - dot(sv, v)/2
    h += dot(sv, minus(mv(transpose(T), u), e))
    h += dot(nv, times(t, nv))/2
    h += dot(sv, minus(minus(v, mv(transpose(T), tv)), mv(transpose(N), nv)))/2
    ct, cn = comm(T, w, s, v), comm(N, t, s, v)
    check(h == -dot(u, ct) + dot(tv, ct)/2 + dot(nv, cn)/2, "six rows")
    return h


def weighted_rows():
    moving = 0
    for i, j, k in product(range(1, 5), repeat=3):
        for _ in range(5):
            t = [vector(j) for _ in range(i)]
            n = [vector(j) for _ in range(k)]
            u, v, e = vector(i), vector(j), vector(j)
            w, s, a = weights(i), weights(j), weights(k)
            cost = localized(t, n, u, v, e, w, s, a)
            moving += cost != 0
            check(localized(t, n, u, v, vector(j), w, s, a) == cost, "mismatch cancellation")
            c = draw()
            check(localized(t, n, u, v, e, [c]*i, [c]*j, [c]*k) == 0, "constant weights")
            E, A, H = vector(i), vector(i), vector(i)
            g = Q(rnd.randrange(16), 16)
            rem = [1-g*x for x in w]
            check(min(rem) >= Q(1, 16), "retained fraction")
            release = [x-y+z for x, y, z in zip(E, A, H, strict=True)]
            lhs = -sum(release)+g*dot(w, E)
            rhs = -dot(rem, release)+g*dot(w, minus(A, H))
            check(lhs == rhs, "keep affine mean")
    check(moving > 250, "moving weights require correction")


def covariance():
    wrong, cross = 0, 0
    for j in range(2, 6):
        for _ in range(32):
            n = 2*j+3
            B = eye(j) + [vector(j) for _ in range(n-j)]
            Bt = transpose(B)
            A = mm(Bt, B)
            C = inv(A)
            f = vector(n)
            mean = mv(C, mv(Bt, [-v for v in f]))
            u = minus(mv(B, mean), [-z for z in f])
            check(mv(Bt, u) == [0]*j, "frozen affine offset")
            z, x = vector(j), vector(n)
            w = weights(n)
            g = Q(3, 7)
            fluct = mv(B, z)
            y = [p+g*q for p, q in zip(u, fluct, strict=True)]
            r = mv(Bt, times(w, u))
            term = g*dot(z, r)
            cross += term != 0
            check((dot(y, times(w, y))-dot(u, times(w, u)))/2 ==
                  g*g*dot(fluct, times(w, fluct))/2+term, "affine cross")
            check(r == [-v for v in comm(Bt, weights(j), w, u)], "localized mean")
            # The full covariance acts on a vector supported by the original reads.
            for d in range(1, j):
                wx = times(x[:d], w[:d]) + [Q(0)]*(n-d)
                ycol = mv(Bt, wx)
                check(ycol[d:] == [0]*(j-d), "read support")
                q = dot(ycol, mv(C, ycol))
                block = [row[:d] for row in C[:d]]
                check(q == dot(ycol[:d], mv(block, ycol[:d])), "principal submatrix")
                check(q <= dot(wx, wx) <= dot(x, x), "contractive covariance")
                bad = inv([row[:d] for row in A[:d]])
                wrong += q != dot(ycol[:d], mv(bad, ycol[:d]))
    check(cross > 100, "dropping the localized cross is invalid")
    check(wrong > 250, "inverse of restriction is incorrect")
    # The conditional covariance is smaller in this two-variable example.
    a = [[Q(2), Q(1)], [Q(1), Q(2)]]
    check(inv(a)[0][0] == Q(2, 3) and 1/a[0][0] == Q(1, 2), "wrong conditioning exposed")

def coupons_and_collar():
    for n in range(9):
        for _ in range(4):
            price = [1+abs(draw()) for _ in range(n)]
            # exp(c b y_i) is represented by the independent rational price_i.
            amount = sum(prod((price[i]-1 for i in s), start=Q(1))
                         for k in range(n+1) for s in combinations(range(n), k))
            check(amount == prod(price), "all strong subsets")
            take = set(range(0, n, 2))
            rem = sum(prod((price[i]-1 for i in s), start=Q(1))
                      for k in range(n+1) for s in combinations(range(n), k) if take <= set(s))
            check(rem == prod((price[i]-1 if i in take else price[i] for i in range(n))),
                  "prescribed labels only once")
    for t in [Q(1, 8), Q(1, 32), Q(1, 128)]:
        for r, b, c in product([Q(i, 256) for i in range(513)], [Q(1, 32), Q(1, 8)],
                               [Q(1, 9), Q(7, 8), Q(1)]):
            wilson = r*r/2
            direct = b*t*r if r > t else c*wilson
            left = wilson-direct
            k2 = r*r*(1-r*r/4)
            weak = c*k2/2 if r <= t else 0
            linear = b*t*r if r > t else 0
            check(0 <= weak + linear <= direct, "clipped dominates weak plus linear")
            check(left >= (1-2*b)*wilson if r > t else left >= 0, "unspent residual")
            check(-left+Q(9, 10)*wilson == Q(9, 10)*direct-left/10, "bare coefficient")
    t, b = Q(1, 2), Q(1, 8)
    check(t*t/2 > b*t*(t+Q(1, 100)), "selection jump cannot be smoothed away")


def margins():
    gamma, sigma = Q(15, 16), Q(61, 60)
    check(gamma*sigma*Q(32, 31) == Q(61, 62), "Holder margin")
    check(gamma*sigma*Q(16, 15) > 1, "sixteen is not enough")
    check(gamma*sigma*Q(4, 3) > 1, "four is not enough")
    check(Q(3, 10)*Q(9, 10)*16 - Q(1, 20) == Q(427, 100) > Q(17, 4), "entropy margin")
    check(Q(3, 10)*Q(9, 10)*15 - Q(1, 20) < 4 + Q(1, 4), "too little action")
    check(16*Q(10, 9) < 2*3**2, "topological margin")
    for J in [*range(250), 10**9, 10**40]:
        width = 2*J+1
        q, n = Q(1, 8*width), 8*width+1
        check(width*(q+Q(1, n)) <= Q(1, 4) < Q(1, 2), "atom margin")
    for _ in range(512):
        a, b, rho, kappa = [abs(draw())+1 for _ in range(4)]
        K, F, h = [abs(draw())+1 for _ in range(3)]
        small = (b*rho/kappa)**2
        check(small == (a*rho/(a*kappa/b))**2, "physical normalization")
        upper = 64*small*(K+F)/h**2
        check(a*a*upper/(2*(a*rho)**2) == 32*(K+F)*b**2/(h*kappa)**2, "global price")
    # Local successes can be highly correlated. Give them a common exceptional atom.
    for n in range(1, 12):
        d = [Q(1, 2**(j+2)) for j in range(n)]
        check(sum(d) <= Q(1, 2), "independence free geometric bound")
        check(max(d) >= prod(d), "correlated bad event")
        if n > 1:
            check(max(d) > prod(d), "independence would undercount a common atom")


def fourth():
    # Enclose pi using the alternating series for Machin's formula.
    def atan(n, terms):
        return sum(Q((-1)**i, (2*i+1)*n**(2*i+1)) for i in range(terms))

    lo = 16*atan(5, 6) - 4*atan(239, 5)
    hi = 16*atan(5, 5) - 4*atan(239, 6)
    check(Q(3141, 1000) < lo < hi < Q(22, 7), "pi enclosure")
    a, theta = Q(71, 4), Q(149, 200)
    check(a+Q(1, 200) < Q(9, 5)*lo**2, "fourth topology")
    check(Q(303, 1000)*hi**2 < 3, "fourth slope")
    check(Q(20, 27) < theta < Q(3, 4), "fourth interval")
    check(theta/Q(499, 500) < Q(747, 1000), "fourth coupling")
    check(Q(4, 3)*Q(747, 1000)*Q(501, 500) == Q(124749, 125000) < Q(499, 500),
          "fourth gaussian")
    check(theta*a*Q(303, 1000)-Q(1, 1000) == Q(400579625, 10**8) > 4+Q(1, 200),
          "fourth count")
    check(theta*16*3/lo**2 < 4, "fourth needs a larger cap")
    for p in (Q(2), Q(3), Q(27, 7), Q(27, 7)+Q(1, 1000000), Q(4), Q(32)):
        upper = 1-1/p
        check((upper > Q(20, 27)) == (p > Q(27, 7)), "strict moment threshold")
        if p > Q(27, 7):
            t = (Q(20, 27)+upper)/2
            # Put the cap at k*pi^2 strictly between the two endpoints.
            k = (Q(4, 3)/t + Q(9, 5))/2
            check(k < Q(9, 5) and 3*t*k > 4 and t*p/(p-1) < 1,
                  "interior witness")
        else:
            check(3*upper*Q(9, 5) <= 4, "incompatible at endpoint")


def main():
    weighted_rows()
    covariance()
    coupons_and_collar()
    margins()
    fourth()
    print(f"PASS {sum(counts.values())} rational checks in {len(counts)} groups")


if __name__ == "__main__":
    main()
