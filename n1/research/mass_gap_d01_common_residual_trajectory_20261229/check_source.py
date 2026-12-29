"""Compare polarized occupation and raw skew minors over the rational numbers.

Use independent rotations on positive and negative lines, including examples
where the two-component mass fails to commute with the overlap matrix.
No determinant or inverse is used to test the singular cases.
"""
from collections import Counter
from fractions import Fraction as Q
from functools import cache
from math import prod


counts = Counter()


def check(tag, left, right):
    if left != right:
        raise ArithmeticError(tag, left, right)
    counts[tag] += 1


def identity(n):
    return [[Q(i == j) for j in range(n)] for i in range(n)]


def multiply(a, b):
    cols = list(zip(*b))
    return [[sum(u*v for u, v in zip(row, col)) for col in cols] for row in a]


def permute_sign(positions):
    return (-1)**sum(x > y for i, x in enumerate(positions) for y in positions[i+1:])


def minor_table(sigma, d, s, ds):
    """All coefficients of the raw source plus their first derivatives.

    Recursion on ordered complements of the observed list. In this basis
    C is a direct sum of skew two by two matrices with upper entry -σ.
    """
    n = len(d)
    a = [[Q()]*n for _ in d]
    b = [[Q()]*n for _ in d]
    for i in range(n):
        j = i ^ 1
        c = (-1)**(1+i % 2)*sigma[i//2]
        for k in range(n):
            e = int(j == k)
            a[i][k] = c*(e-s[j]*(e-d[j][k])*s[k])
            b[i][k] = -c*(e-d[j][k])*(ds[j]*s[k]+s[j]*ds[k])
    for i in range(n):
        for j in range(n):
            check("skew", (a[i][j], b[i][j]), (-a[j][i], -b[j][i]))

    @cache
    def pair(t):
        if not t:
            return Q(1), Q()
        i = t[0]
        raw, deriv = Q(), Q()
        for p in range(1, len(t)):
            j = t[p]
            if a[i][j] or b[i][j]:
                f, g = pair(t[1:p]+t[p+1:])
                raw += (-1)**(p-1)*a[i][j]*f
                deriv += (-1)**(p-1)*(a[i][j]*g+b[i][j]*f)
        return raw, deriv

    table = {}
    for mask in range(1 << n):
        if mask.bit_count() % 2:
            continue
        out = tuple(i for i in range(n) if mask >> i & 1)
        t = tuple(i for i in range(n) if not mask >> i & 1)
        phase = prod(-v for v in sigma)*(-1)**(len(out)//2)*permute_sign(out+t)
        table[mask] = tuple(phase*v for v in pair(t))
    return table


def contact(table, sigma, sign):
    for k, v in enumerate(sigma):
        both = 3 << (2*k)
        for mask in table:
            if mask & both == both:
                table[mask] = tuple(a+sign*v*b for a, b in zip(table[mask], table[mask ^ both]))
    return table


def orthogonal(sigma):
    w = identity(2*len(sigma))
    for v in [1, -1]:
        same = [i for i, t in enumerate(sigma) if t == v]
        for k, j in zip(same, same[1:]):
            for z in range(2):
                i, l = 2*k+z, 2*j+z
                w[i], w[l] = ([a*u+b*v for u, v in zip(w[i], w[l])]
                              for a, b in ((Q(3, 5), Q(4, 5)), (Q(-4, 5), Q(3, 5))))
    return w


def run(blocks, zero, one):
    sigma = [1, -1]*len(blocks)+list(zero)+list(one)
    n = 2*len(sigma)
    d = identity(n)
    for z, (u, v) in enumerate(blocks):
        check("circle", u*u+v*v, 1)
        for h in range(2):
            i = 4*z+h
            d[i][i] = d[i+2][i+2] = u*u
            d[i][i+2], d[i+2][i] = u*v, -u*v
    for j in range(4*len(blocks), 4*len(blocks)+2*len(zero)):
        d[j][j] = Q()
    w = orthogonal(sigma)
    d = multiply(multiply(w, d), list(zip(*w)))
    check("overlap", multiply(list(zip(*d)), d),
          [[(d[i][j]+d[j][i])/2 for j in range(n)] for i in range(n)])
    old = contact(minor_table(sigma, d, [Q(1)]*n, [Q()]*n), sigma, -1)
    index = 2*sum(zero)
    # One index-two control is deliberately outside the sector. Its sign is reversed.
    if index % 4:
        check("control", index, 2)
    else:
        counts["admitted"] += 1
    charge = {mask: sum(sigma[i//2] for i in range(n) if mask >> i & 1) for mask in old}
    for mask, (value, _) in old.items():
        if value:
            check("saturation", charge[mask], index)

    for plus, minus in [(Q(1), Q(1)), (Q(1), Q(4, 5)), (Q(3, 5), Q(12, 13)),
                        (Q(7, 8), Q(7, 8)), (Q(9, 10), Q(1))]:
        s = [plus if v == 1 else minus for v in sigma for _ in range(2)]
        mass = [1-c*c for c in s]
        # d/dτ for m_σ exp(2στ) at τ=0, including differentiation of free factors.
        ds = [-sigma[j//2]*m/c for j, (m, c) in enumerate(zip(mass, s))]
        direct = minor_table(sigma, d, s, ds)
        lifted = dict(old)
        signed = {key: entry[0] for key, entry in old.items()}
        for j, v in enumerate(sigma):
            extra = 3 << (2*j)
            for mask in lifted:
                if mask & extra:
                    continue
                p, q = lifted[mask]
                r, t = lifted[mask | extra]
                coeff = mass[2*j]*v
                lifted[mask] = p+coeff*r, q+coeff*(t+2*v*r)
                signed[mask] -= coeff*signed[mask | extra]
        for mask, (w0, w1) in lifted.items():
            check("axial derivative", w1+charge[mask]*w0, index*w0)
            check("quarter turn", (-1)**((charge[mask]//2) % 2)*signed[mask],
                  (-1)**((index//2) % 2)*w0)
            letters = [j for j in range(n) if mask >> j & 1]
            product = prod((s[j] for j in letters), start=Q(1))
            log_derivative = sum(ds[j]/s[j] for j in letters)
            lifted[mask] = product*w0, product*(w1+w0*log_derivative)
        restored = contact(lifted, sigma, 1)
        for mask in direct:
            check("contact", restored[mask][0], direct[mask][0])
            check("contact derivative", restored[mask][1], direct[mask][1])
        counts["backgrounds"] += 1


if __name__ == "__main__":
    h, k = (Q(3, 5), Q(4, 5)), (Q(5, 13), Q(-12, 13))
    for case in [
        ([h], [], []),
        ([h, k], [], []),
        ([h, k], [1], [-1]),
        ([h], [1, 1], [-1, -1]),
        ([h], [-1, -1], [1, 1]),
        ([], [1, -1, 1, -1], [1, -1]),
        ([(Q(), Q(1)), h, k], [], []),
    ]:
        run(*case)
    check("scope", (counts["admitted"], counts["control"]), (6, 1))
    print("PASS", dict(counts))
