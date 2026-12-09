"""Exact rational checks of the padded Gram and Chebyshev proof, not a Wilson mixing simulation."""
from fractions import Fraction as F
from itertools import product


def mat(n, m):
    return [[F(0) for _ in range(m)] for _ in range(n)]


def transpose(a):
    return list(map(list, zip(*a)))


def mm(a, b):
    c = mat(len(a), len(b[0]))
    for i, row in enumerate(a):
        for k, v in enumerate(row):
            if v:
                for j, w in enumerate(b[k]):
                    if w:
                        c[i][j] += v*w
    return c


def sub(a, ix):
    return [[a[i][j] for j in ix] for i in ix]


def gram(a):
    return mm(transpose(a), a)


def add(a, b, t=1):
    return [[v+t*w for v, w in zip(x, y)] for x, y in zip(a, b)]


def det(a):
    b = [list(x) for x in a]
    out = F(1)
    for j in range(len(b)):
        k = next((k for k in range(j, len(b)) if b[k][j]), None)
        if k is None:
            return F(0)
        if k != j:
            b[j], b[k] = b[k], b[j]
            out = -out
        out *= b[j][j]
        for i in range(j+1, len(b)):
            if b[i][j]:
                u = b[i][j]/b[j][j]
                for k in range(j+1, len(b)):
                    b[i][k] -= u*b[j][k]
        # b[i][j] is never read again
    return out


def inverse(a):
    n = len(a)
    b = [list(r)+[F(i==j) for j in range(n)] for i, r in enumerate(a)]
    for j in range(n):
        k = next(i for i in range(j, n) if b[i][j])
        b[k], b[j] = b[j], b[k]
        b[j] = [v/b[j][j] for v in b[j]]
        for i in range(n):
            if i != j and b[i][j]:
                u = b[i][j]
                b[i] = [v-u*w for v, w in zip(b[i], b[j])]
    return [x[n:] for x in b]


def trprod(a, b):
    return sum(x*b[j][i] for i, row in enumerate(a) for j, x in enumerate(row))


def T(k, x):
    if k == 0:
        return F(1)
    a, b = F(1), x
    for _ in range(k-1):
        a, b = b, 2*x*b-a
    return b


ngram = npath = ntan = nreject = ncheb = 0
for seam, seed in product([-1,1], range(3)):
    n = 19
    d = mat(n,n)
    for i in range(n):
        d[i][i] = 9+F((i+seed)%3,4)
        d[i][(i+1)%n] = (-1)**((i+seed)%2)*(seam if i==n-1 else 1)
        d[i][(i-1)%n] = F(((i+seed)%3)+1,5)*(seam if i==0 else 1)
    ix = list(range(2,17))
    q = gram(d)
    qj = sub(q, ix)
    cols = [[r[i] for i in ix] for r in d]
    assert qj == gram(cols)
    leak = gram([r for i,r in enumerate(cols) if i not in ix])
    assert qj == add(gram(sub(d,ix)),leak)
    assert any(any(row) for row in leak)
    assert det(qj) > det(gram(sub(d,ix))) > 0
    ngram += 2
    nreject += 1
    # Radius-two-to-the-k bound tests on a moving central block.
    last, lastj = q, qj
    for k in range(1,4):
        safe = list(range(2+2*k,17-2*k))
        assert sub(last,safe) == sub(lastj,[i-2 for i in safe])
        npath += len(safe)**2
        last, lastj = mm(last,q),mm(lastj,qj)
    # Jacobi on both full and compressed Grams, for rank-one mass and a bond.
    for j in [9,10]:
        z = mat(n,n); z[9][j] = F(1)
        dq = add(mm(transpose(z),d),mm(transpose(d),z))
        qp = gram(add(d,z)); qm = gram(add(d,z,-1))
        for keep in [list(range(n)),ix]:
            a, tangent = sub(q,keep),sub(dq,keep)
            # By Cauchy-Binet, det Gram(D+tZ) with rank-one Z has degree ≤2.
            deriv = (det(sub(qp,keep))-det(sub(qm,keep)))/2
            assert trprod(inverse(a),tangent) == deriv/det(a)
            if keep == list(range(n)):
                assert trprod(inverse(a),tangent)/4 == trprod(inverse(d),z)/2
            ntan += 1

g,M=F(1,2),F(2)
lo,hi=g*g,M*M
for s in range(16):
    norm = T(s+1,(hi+lo)/(hi-lo))
    for i in range(65):
        t=lo+(hi-lo)*F(i,64)
        err = abs(T(s+1,(hi+lo-2*t)/(hi-lo))/norm/t)
        assert err <= (2/lo)*((M-g)/(M+g))**(s+1)
        ncheb += 1
print(f"PASS: {ngram} rational rectangular-Gram/leakage identities, {nreject} rejected truncated-square replacements, {npath} padded path entries, {ntan} exact mass/bond logdet tangents, {ncheb} Chebyshev inverse bounds.")
