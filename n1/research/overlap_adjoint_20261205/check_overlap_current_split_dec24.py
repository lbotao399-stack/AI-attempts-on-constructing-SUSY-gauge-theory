"""Exact finite checks for current splittings and equation hits, issue 305.

Li Botao, operator. OpenAI Codex GPT-6 /root, 24 December 2026 UTC.
No analytic limit or probability comparison is inferred from these tests.
"""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, permutations, product
from math import comb, factorial, prod
from random import Random

from sympy import I, Matrix, cancel, diag, eye, kronecker_product, symbols, zeros


counts = Counter()


def check(label, condition):
    if not condition:
        raise AssertionError((label, counts[label]))
    counts[label] += 1


def pf(matrix):
    def expand(t):
        if not t:
            return 1
        return sum((-1)**(i+1)*matrix[t[0], t[i]]*expand(t[1:i]+t[i+1:])
                   for i in range(1, len(t)))
    return expand(tuple(range(matrix.rows)))


def kernel():
    m, z = symbols("m z", positive=True)
    j = Matrix([[0, 1], [-1, 0]])
    rows = eye(4).extract([0, 1, 0, 1, 2, 3], range(4))
    block = rows*diag(j, j)*rows.T/m
    common = z*block
    partial = block.copy()
    partial[:2, :2] *= z
    check("common kernel mark", pf(common) == 0)
    check("wrong type mark", cancel(m**2*pf(partial)-(z-1)/m) == 0)
    check("top volume", cancel(m**2*pf(common.extract([0, 1, 4, 5],
                                                       [0, 1, 4, 5]))-z**2) == 0)
    check("two slots", (m**2*block[0, 1]).subs(m, 0) == 0)
    rng = Random(305121)
    for k in range(1, 6):
        p = Matrix(k, k, [rng.randrange(-5, 6) for _ in range(k*k)])
        r = Matrix(k, 4, [rng.randrange(-5, 6) for _ in range(k*4)])
        for mass in (Q(1, 2), Q(1, 5), Q(1, 13)):
            upper = zeros(k).row_join(p)
            lower = (-p.T).row_join(r*diag(j, j)*r.T/mass)
            check("every equation matched",
                  pf(upper.col_join(lower)) == (-1)**comb(k, 2)*p.det())
    # With repeated rows, summing the signed determinants before
    # taking absolute values at one common degeneracy preserves zero.
    for take in combinations(range(6), 4):
        sub = rows.extract(take, range(4))
        check("oriented four slots", pf(sub*diag(j, j)*sub.T) == sub.det())
    for l in range(1, 6):
        for n in range(l, l+4):
            b = Matrix(2*l, 2*n, [rng.randrange(-2, 3) for _ in range(4*l*n)])
            s = [Q(1, k+2) for k in range(n)]
            w = diag(*(j/t for t in s))
            total = 0
            absolute = 0
            for selected in combinations(range(n), l):
                cols = [2*k+off for k in selected for off in (0, 1)]
                term = b.extract(range(2*l), cols).det()*prod(
                    s[k] for k in range(n) if k not in selected)
                total += term
                absolute += abs(term)
            check("skew pair expansion", total == prod(s)*pf(b*w*b.T))
            bound = Q(l**l, factorial(l))*prod(sorted(s)[l:])
            check("deleted volume bound", absolute**2 <= bound**2*prod(
                b.row(i).dot(b.row(i)) for i in range(2*l)))


def path_lengths():
    # Noncommuting matrices at sign orders 0,1,2. Compare independent
    # convolution and enumeration by total length, including reversals.
    a = [Matrix([[1, 1], [1, 0]]), Matrix([[2, 0], [0, -1]]),
         Matrix([[0, 1], [1, 3]])]
    check("noncommuting orders", a[0]*a[1] != a[1]*a[0])
    pieces = {0: eye(2)}
    for d in range(1, 7):
        new = {}
        for length, value in pieces.items():
            for i, u in enumerate(a):
                key = length+2*i+1
                new[key] = new.get(key, zeros(2))+value*u
        direct = {}
        for word in product(range(3), repeat=d):
            key = sum(2*i+1 for i in word)
            direct[key] = direct.get(key, zeros(2))+prod((a[i] for i in word),
                                                          start=eye(2))
        check("ordered total length", new == direct)
        check("whole polynomial", sum(new.values(), zeros(2)) == sum(a, zeros(2))**d)
        for limit in range(5*d+1):
            retained = sum((v for k, v in new.items() if k <= limit), zeros(2))
            check("whole reversed path", retained == retained.T)
        pieces = new
    check("each factor alone fails", 3 < 2*(2*1+1))
    prev, cur = [1], [0, 1]
    for i in range(2, 81):
        nxt = [0]+[2*x for x in cur]
        for u, v in enumerate(prev):
            nxt[u] -= v
        check("cosine coefficient sum", sum(map(abs, nxt)) <= 3**i)
        for t in (Q(-1), Q(-1, 2), Q(0), Q(3, 5), Q(1)):
            check("cosine polynomial", abs(sum(v*t**k for k, v in enumerate(nxt))) <= 1)
        prev, cur = cur, nxt


def commutators():
    a = Matrix([[2, 1, 3], [1, -1, 0], [3, 0, 5]])
    x = diag(-3, 1, 6)
    y = diag(7, 0, 2)
    k = a*(a*a+eye(3)).inv()
    check("derivative does not commute", x*k != k*x)
    for width in range(1, 6):
        for word in product((x, y), repeat=width):
            d = k
            for coord in word:
                d = coord*d-d*coord
            for i, j in product(range(3), repeat=2):
                check("Taylor coordinate differences", d[i, j] == k[i, j]*prod(
                    coord[i, i]-coord[j, j] for coord in word))
            # Left, middle, right Leibniz terms. The endpoints can be
            # differentiated repeatedly or both in the same word.
            b = a*k*a
            for coord in word:
                b = coord*b-b*coord
            full = zeros(3)
            for slots in product(range(3), repeat=width):
                factors = [a, k, a]
                for coord, slot in zip(word, slots):
                    v = factors[slot]
                    factors[slot] = coord*v-v*coord
                full += prod(factors, start=eye(3))
            check("both differentiated ends", b == full)
    for order in (1, 3):
        for power, t, s in product(range(9), range(-3, 4), range(-3, 4)):
            known = sum(comb(power, j)*(t-s)**j*s**(power-j)
                        for j in range(min(order, power)+1))
            remainder = sum(comb(power, j)*(t-s)**j*s**(power-j)
                            for j in range(order+1, power+1))
            check("one endpoint expansion", t**power-known == remainder)

def rotations():
    # The orientation-preserving signed permutations reproduce the
    # Haar first and second moments in the adjoint representation.
    group = [eye(3).extract(p, range(3))*diag(*s)
             for s in product((1, -1), repeat=3) for p in permutations(range(3))]
    group = [u for u in group if u.det() == 1]
    check("finite rotation count", len(group) == 24)
    check("site mean", sum(group, zeros(3)) == zeros(3))
    for i, j, k, l in product(range(3), repeat=4):
        check("second Haar moment", 3*sum(u[i, j]*u[k, l] for u in group)
              == len(group)*int(i == k and j == l))
    for v, w in product((Matrix([1, 2, 3]), Matrix([5, -2, 1])), repeat=2):
        for i in range(3):
            b = [(u*v)[i] for u in group]
            c = [(u*w)[i] for u in group]
            check("separate roots", sum(s*t for s, t in product(b, c)) == 0)
            check("group equal roots", 3*sum(s*t for s, t in zip(b, c))
                  == len(group)*v.dot(w))
    for l in range(1, 17):
        n = 32*3**l
        widths = [3**j for j in range(l)]
        check("aligned coefficients", sum((n//h)**4*Q(h**4, n**4*l)
                                           for h in widths) == 1)
        check("aligned column squared", n**4*sum(Q(1, n**2) for h in widths)**2/l == l)
        check("width sum", sum(h**4 for h in widths) <= 2*widths[-1]**4)
    for order in range(2, 32):
        exponent = 2*order-4
        check("site cumulant power", (exponent == 0) == (order == 2)
              and (order == 2 or exponent >= 2))


def contact():
    e = Matrix([[0, 1], [-1, 0]])
    x, z = Matrix([[0, 1], [1, 0]]), diag(1, -1)
    c = kronecker_product(x, e)
    g = [kronecker_product(z, eye(2)),
         *(kronecker_product(I*e, t) for t in (x, -I*e, z))]
    for mu in g:
        total = zeros(4)
        for r, s in combinations(range(4), 2):
            m = g[r]*g[s]*mu
            a = c.inv()*m.T
            check("three gammas", m.T*c*m == -c)
            check("charge contraction", a.T*c*a == c.inv())
            for i, j, k, l in product(range(4), repeat=4):
                u = a.extract([i, j], [k, l])
                v = zeros(2).row_join(u).col_join((-u.T).row_join(zeros(2)))
                check("two hits sign", pf(v) == -u.det())
                total[k, l] += c[i, j]*pf(v)
        check("six planes and spin order", total == -12*c.inv())
    check("field order", (-1)**comb(4, 2) == 1 and (-1)**comb(2, 2) == -1)


def scales():
    h = Q(1, 5)
    b = -Q(1, 3)
    check("fourth power physical", -3+4-5*h == 0)
    check("two projected columns", -2-5*b == -Q(1, 3))
    check("worst two current", 1-5*b == Q(8, 3))
    check("second power mixed", -1+2-3*h == Q(2, 5) and 1-3*b == 2)
    check("all periods larger cut", 1-5*Q(1, 4) == -Q(1, 4))
    check("integrable row", 10*Q(1, 2) > 4)
    check("weighted Fourier error", -40+4+16 < -4)
    check("exceptional rank", Q(1, 8)*4 == Q(1, 2) < 1)
    check("discarded terms", Q(8, 3)+Q(4+12-40, 8) == -Q(1, 3))
    check("discarded one side", 2+Q(4-40, 8) < 0)
    check("Gaussian height", Q(1, 2)+Q(1, 2) == 1 and Q(3, 2)+Q(1, 2) == 2)
    check("Gaussian path range", Q(1, 2)-Q(3, 2) == -1)
    check("volume beats exponent", max(Q(3, 2), 2, 3+h) < 4)
    eta = Q(1, 10**8)
    check("deletion loss", -3-2*eta+4*eta/4 == -3-eta)
    check("candidate cubes", 3+eta+4*eta/4 == 3+2*eta)
    check("no low subtraction", 2*Q(1, 4)**2 <= Q(1, 2)**2)
    for i in range(1, 25):
        eps = Q(i, 48)
        check("root weight gain", 2*(Q(1, 2)-eps)-1 == -2*eps)
    for j in range(1, 14):
        for t in range(1, 22):
            check("radius subset bound", comb(2*j+t, t)*factorial(t) <= (2*j+t)**t)


if __name__ == "__main__":
    kernel()
    path_lengths()
    commutators()
    rotations()
    contact()
    scales()
    print(dict(counts))
    print("Total exact checks", sum(counts.values()))
