"""Exact controls of the projected degree and the scalar budget. Python >= 3.9."""
from fractions import Fraction as Q
from math import comb
from random import Random


def require(x):
    if not x:
        raise ArithmeticError("projection or budget control failed")


# The three charge quartets and pivot calculation follow SeaSquare/centered.py.
C = ((0, 1, 0, 0), (-1, 0, 0, 0), (0, 0, 0, 1), (0, 0, -1, 0))
J = ((0, 0, 1, 0), (0, 0, 0, -1), (-1, 0, 0, 0), (0, 1, 0, 0))
R = range(4)
levels = [(Q(0), Q(1)), (Q(3, 5), Q(4, 5)), (Q(5, 13), Q(12, 13))]
size = 4*len(levels)
rng = Random(3052143)


def mul(a, b):
    return [[sum(a[i][k]*b[k][j] for k in R) for j in R] for i in R]


def mat(x, y):
    return [[x*(i == j)+y*J[i][j] for j in R] for i in R]


def pf(a):
    """Skew elimination with changing pivots, independent of any Wick expansion."""
    a = [list(map(Q, row)) for row in a]
    n = len(a)
    require(all(a[i][j] == -a[j][i] for i in range(n) for j in range(i+1)))
    z = Q(1)
    for i in range(0, n, 2):
        j = i+1
        h = next((k for k in range(j, n) if a[i][k]), None)
        if h is None:
            return 0
        if h != j:
            z = -z
            a[j], a[h] = a[h], a[j]
            for row in a:
                row[j], row[h] = row[h], row[j]
        r = a[i][j]
        z *= r
        for y in range(j+1, n):
            for k in range(y+1, n):
                a[y][k] += (a[i][k]*a[j][y]-a[i][y]*a[j][k])/r
                a[k][y] = -a[y][k]
    return z


def extended_pf(f, m):
    k = len(f)
    a = [[0]*(size+k) for _ in range(size+k)]
    for j, (c, s) in enumerate(levels):
        b = mul(C, mat(c*c + m*s*s, (1-m)*c*s))
        require(pf(b) == c*c + (m*s)**2)
        for u in R:
            for v in R:
                a[4*j+u][4*j+v] = b[u][v]
    for i, row in enumerate(f):
        for u in range(size):
            a[u][size+i], a[size+i][u] = row[u], -row[u]
    return (-1)**(k//2) * pf(a)



def difference(table, d, start=0):
    return sum((-1)**(d-i)*comb(d, i)*table[i+start] for i in range(d+1))


def degree():
    # The root is used up to a scale constant per height. No factor depends on z.
    V = [mat(s*s+s, -c*s) for c, s in levels]
    count = sharp = failed = nonzero = zero_sharp = 0
    for d in range(3, 7):
        for j in range(6):
            keep = rng.sample(range(size), 5)
            rows = [[rng.randrange(-5, 6) for _ in range(size)] for _ in range(2*d)]
            for m in (Q(0), Q(1, 73), Q(1)):
                for k in (4, 5):
                    table = []
                    for z in range(-2, 5):
                        f = []
                        for row in rows:
                            a = [v*(z if i in keep[:k] else 1) for i, v in enumerate(row)]
                            f.append([sum(a[4*l+r]*V[l][r][i] for r in R)
                                      for l in range(len(levels)) for i in R])
                        table.append(extended_pf(f, m))
                    count += 1
                    nonzero += int(bool(table[3]))
                    require(difference(table, 6) == 0)
                    if k == 4:
                        require(difference(table, 5) == difference(table, 5, 1) == 0)
                        tight = bool(difference(table, 4))
                        sharp += tight
                        zero_sharp += tight and not m
                    else:
                        failed += bool(difference(table, 5))
    require(min(sharp, failed, zero_sharp) > 1 and nonzero > 24)
    print("bordered Pfaffians", count*7, "nonzero at natural scale", nonzero)
    print("rank-four degree attained", sharp, "including at mass zero", zero_sharp)
    print("degree-four failures with five directions", failed)


def budget():
    samples = short = 0
    for s in range(1, 21):
        a = Q(2, s)
        fee = (1+a)**(s+2)/a**2
        require(fee == Q((s+2)**(s+2), 4*s**s))
        for k in range(1, 65):
            b = Q(k, 65)
            # Unit total action. b is the residual fraction and x equals radius squared.
            x = min(Q(1), a*b)
            require((x*(1-b)+b)**(s+2) <= fee*b**s*x**2)
            if x < 1:
                require((x+b)**(s+2) == fee*b**s*x**2)
                short += 1
            # Independently check the good and exceptional costs with t/window = b.
            D = Q(k+3, k+1)
            M, P = Q(k, 11), Q(2*k+7, 9)
            good = D + (1/b-1)*b*D
            require(P*good**s + M*b**s*(D/b)**s <= D**s*(2**s*P+M))
            samples += 1
    print("exact budgets", samples, "interior choices", short)


def rare():
    # Tiny event in probability, large under energy. These are scalar examples.
    for k in range(3, 90):
        t = Q(1, k)
        p = t*t
        require(p/t**2 == 1 and p*(1/t)**3 > 1)
        require(p*t*(1/t)**3 == 1)
    print("unweighted exceptional-set failures", 87)


if __name__ == "__main__":
    degree()
    budget()
    rare()
