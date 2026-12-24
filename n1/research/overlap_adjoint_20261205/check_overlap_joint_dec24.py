"""Exact finite controls for the joint thermal overlap estimates on #305.

Li Botao, operator. OpenAI Codex GPT-6 /root, 24 December 2026 UTC.
These exercises concern finite algebra, geometry and exponents only.
"""
from collections import Counter
from fractions import Fraction as Q
from functools import cache
from itertools import combinations, product
from math import factorial, prod

from sympy import Matrix, Rational as F, diag, eye, kronecker_product as tensor, zeros

counts = Counter()


def check(name, condition):
    if not condition:
        raise AssertionError((name, counts[name]))
    counts[name] += 1


def powers():
    e = Q(1, 10**8)
    scale = Q(19, 25)
    d = 1+scale
    check("smoothed remainder", -4*scale < -3-3*e)
    check("entropy", d-Q(9, 5) == -Q(1, 25))
    check("transmission", d-4 == -Q(56, 25))
    check("strip", d-4-2*e < -Q(56, 25))
    check("charge at first split", 4*(1+e/4)-4-2*e == -e)
    check("width separation", 40000+4-50000 < -8)
    check("rank entry", 412-10000//4 < -8)
    check("terminal degree", 3*e/512 < e/32)
    for p in range(2, 258):
        check("moment interpolation", Q(1, 32*(2*p-1)) > Q(1, 64*p))
        check("factorial", factorial(2*p) >= factorial(p)*p**p)
        check("variation factor", p**p*Q(1, factorial(p)) <= 3**p)
        check("log series", Q(3, 3*p) == Q(1, p))
    for i, j in product(range(19), repeat=2):
        w = Q(1, 9**abs(i-j))
        check("same root", w == Q(min(3**i, 3**j), max(3**i, 3**j))**2)
        a = Q(1, 32*3**11)
        check("common births",
              sum((a*3**k for k in range(min(i, j))), Q()) ==
              a*(min(3**i, 3**j)-1)/2)
    for i in range(19):
        check("Schur", sum(Q(1, 9**abs(i-j)) for j in range(19)) < Q(5, 4))
    for start in range(6):
        for stop in range(start, 10):
            pressure = [Q((-2)**i+1, 3**i) for i in range(11)]
            subtotal = pressure[start]+sum(pressure[i+1]-pressure[i]
                                           for i in range(start, stop))
            check("residual", pressure[10]-subtotal == pressure[10]-pressure[stop])
    for x in range(1, 46):
        for z in range(1, 18):
            # Derivative in y of log(y+s^2)-u-u^2/2 without the 1/4.
            y, ss = Q(x, 41), Q(z, 17)
            u = ss/(y+ss)
            check("comparison slope", (1+u+u*u)/(y+ss) <= 3/ss)
            check("log derivative", 3*y*u**3 <= 3*(y+ss)*(1-u**3))


def masks():
    # A range-(2k+1) term can join deep points only within one exterior.
    # Squaring a retained long term against a short one never reaches I.
    for size, left, d, origin in product((72, 94, 133), (14, 24),
                                         (9, 13), (0, 3, 19)):
        region = ([0]*d+[1]*left+[0]*d+[2]*(size-2*d-left))
        region = region[origin:]+region[:origin]
        dist = [min(min(abs(x-y), size-abs(x-y))
                    for y in range(size) if region[y] != region[x])
                for x in range(size)]
        for k in range(2, 10):
            reach = 2*k+1
            deep = {x for x in range(size) if region[x] and dist[x] > reach}
            check("boundary count", size-len(deep) <= 2*d+4*reach)
            for x in deep:
                check("paths stay inside",
                      all(region[(x+u) % size] == region[x]
                          for u in range(-reach, reach+1)))
                check("short cross", all(region[(x+u) % size] != 0
                                         for u in range(-3, 4)))
    for n in (3**5, 3**6, 3**7):
        for ell in range(1, 20):
            short, size = ell//2+1, 32*n
            for shift in range(ell):
                check("shared corner", shift+short <= 2*ell)
                check("separation", shift+4*ell > 2*ell+ell)
                check("cyclic distance", n+shift < size//2)
    # An actual complex off-diagonal block, positive noncommuting diagonals.
    from sympy import I
    for k in range(1, 9):
        L = Matrix([[6+k, I], [-I, 5]])
        R = Matrix([[8, 1], [1, 4+k]])
        P = Matrix([[1], [I]])
        W = Matrix([[F(2, k+1)], [1]])
        F0 = P*W.H
        block = L.row_join(F0).col_join(F0.H.row_join(R))
        schur = R-F0.H*L.inv()*F0
        check("inverse cut", block.inv()[:2, 2:] == -L.inv()*F0*schur.inv())
        rho = 1-(P.H*L.inv()*P)[0]*(W.H*R.inv()*W)[0]
        check("determinant cut", block.det() == L.det()*R.det()*rho > 0)
        check("noncommuting cut", L*F0 != F0*R)


def pfaffians(B):
    check("skew", B.T == -B)

    @cache
    def pf(indices):
        if not indices:
            return F(1)
        if len(indices) % 2:
            return F(0)
        i = indices[0]
        return sum(((-1)**(k+1)*B[i, indices[k]]*pf(indices[1:k]+indices[k+1:])
                    for k in range(1, len(indices)) if B[i, indices[k]]), F(0))
    return pf


def subs(n):
    for size in range(n+1):
        yield from combinations(range(n), size)


def charge(n):
    J = Matrix([[0, 1], [-1, 0]])
    return tensor(diag(-J, J), eye(n))


def circular(u):
    return Matrix([[1, u], [-u, 1]])/(1+u*u)


def rotated(matrix):
    return tensor(eye(4), matrix)


def model(zero, angle):
    # Two copies of spin with one possible complete quartet at zero.
    W = zeros(8)
    for j, block in enumerate((zeros(2) if zero else circular(F(-1, 7)),
                               circular(F(2, 3)))):
        for k in range(2):
            rows = (2*k+j, 4+2*k+j)
            for x, y in product(range(2), repeat=2):
                W[rows[x], rows[y]] = block[x, y]
    O = rotated(Matrix([[3, -4], [4, 3]])/5) if angle else eye(8)
    D = O*W*O.T
    check("circle", D.T*D == (D+D.T)/2)
    check("charge symmetry", D.T*charge(2) == charge(2)*D)
    return D


def scaled_kernels(Dm, steps):
    # Variables here are sqrt(h)*chi_h, so all kernel entries are rational.
    # The Jacobian leaves h^(n/2)/Pf(C) on a birth from width h.
    matrix = charge(2)*Dm
    maps = [eye(8)]
    scalar = F(1)
    starts = [0]
    for j, U in enumerate(steps):
        n = U.rows
        C = charge(n//4)
        h = 3**j
        B = zeros(n, matrix.rows+n)
        B[:, starts[-1]:matrix.rows] = -U
        B[:, matrix.rows:] = eye(n)
        starts.append(matrix.rows)
        matrix = diag(matrix, zeros(n))+B.T*C*B/h
        maps.append(U*maps[-1])
        scalar *= F(h**(n//2), (-1)**(n//4))
    return matrix, maps, scalar, starts

def chain():
    C = charge(2)
    U = rotated(Matrix([[5, 12], [-12, 5]])/13)
    W = rotated(Matrix([[3, -4]])/5)
    kernel_readings = []
    for zero, m in product((False, True), (F(0), F(1, 23), F(2, 5))):
        D = model(zero, True)
        Dm = m*eye(8)+(1-m)*D
        K, maps, scalar, starts = scaled_kernels(Dm, (U, W))
        # Two equations, one fine ordinary and five actual retained fields.
        # Widths 1,3,9 represented by levels 0,1,2. No loss of birth contacts.
        levels = (0, 2, 0, 1, 2, 1, 2, 2)
        n = K.rows
        rows = zeros(len(levels), n)
        fine = []
        for p, lev in enumerate(levels):
            R = maps[lev]
            row = Matrix(1, R.rows, lambda i, j: (7*p+3*j*j+5*p*j+4) % 13-6)
            fine.append(row*R)
            if p < 2:
                rows[p, :8] = 3*fine[p]*Dm
            else:
                rows[p, starts[lev]:starts[lev]+R.rows] = row/3
        M = diag(K, zeros(8))
        M[n:, :n] = rows
        M[:n, n:] = -rows.T
        E = 3*Matrix.vstack(*fine[:2])
        M[n:n+2, n:n+2] = -E*Dm*C.inv()*E.T
        direct = pfaffians(M)
        p0 = pfaffians(C*Dm)(tuple(range(8)))
        target = zeros(8)
        if p0:
            for i, j in combinations(range(8), 2):
                vw = fine[i]*C.inv()*fine[j].T
                if i < 2 <= j:
                    target[i, j] = vw[0]
                if i >= 2:
                    birth = F(3**min(levels[i], levels[j])-1, 2)
                    mean = (fine[i]*Dm.inv()*C.inv()*fine[j].T)[0]
                    target[i, j] = (mean+birth*vw[0])/9
            expected = pfaffians(target-target.T)
        for subset in subs(8):
            value = scalar*direct(tuple(range(n))+tuple(n+p for p in subset))
            if p0:
                check("ordered Berezin", value == p0*expected(subset))
            else:
                if len(subset) % 2 or len(subset) < 4:
                    check("quartet vanishing", value == 0)
                elif value:
                    kernel_readings.append((subset, value))
        direct.cache_clear()
    check("quartet active", any(len(ids) == 4 for ids, _ in kernel_readings))
    check("higher active", any(len(ids) > 4 for ids, _ in kernel_readings))


def body():
    C = charge(2)
    for zero, m, angle, mixing in product((False, True),
                                          (F(0), F(1, 5), F(7, 8)),
                                          (False, True), (False, True)):
        D = model(zero, angle)
        Dm = m*eye(8)+(1-m)*D
        U = rotated(Matrix([[5, 12], [-12, 5]])/13) if mixing else eye(8)
        W = rotated(Matrix([[3, 4]])/5) if mixing else rotated(Matrix([[0, 1]]))
        p0 = pfaffians(C*Dm)(tuple(range(8)))
        if m:
            R = Dm.inv()-eye(8)
            check("mass parabola", (R+R.T)/2 == m/(1-m)*R.T*R)
        previous = F(1)
        for depth in (1, 2):
            K, maps, scalar, starts = scaled_kernels(Dm, (U, W)[:depth])
            M = maps[-1]
            n, h = M.rows, 3**depth
            c, s = F(h-1, 2*h), F(h+1, 2*h)
            x, alpha = F(2, h+1), F(2, h-1)
            L = Dm+alpha*M.T*M
            top = c**(n//2)*pfaffians(C*L)(tuple(range(8)))
            # Density at zero in the original unscaled physical coordinate.
            direct = pfaffians(K)
            prefactor = F(scalar, h**(n//2))
            # The second toy output has just ONE spin block. Its Pf(C) is -1.
            # Keep this sign here, even though all full thermal grids have +1.
            spin_sign = pfaffians(charge(n//4))(tuple(range(n)))
            check("spin sign", spin_sign == (-1)**(n//4))
            check("top orientation", spin_sign*top ==
                  prefactor*direct(tuple(range(starts[-1]))))
            ph = top/s**(n//2)
            check("body order", p0 <= ph <= previous)
            if depth == 2:
                check("body change", ph**2 == previous**2*Fdet)
            previous = ph
            if not top:
                check("lost quartet", not any(direct(tuple(range(starts[-1]))+
                                         tuple(starts[-1]+i for i in subset))
                                         for subset in subs(n)))
                continue
            A = (1+alpha)*(eye(n)-alpha*M*L.inv()*M.T)
            check("empty insertion", ph**2*A.det() == p0**2)
            check("action sign", A.T*charge(n//4) == charge(n//4)*A)
            # Compare complementary coefficients of the whole image density.
            retained = pfaffians(charge(n//4)*A/s)
            for subset in subs(n):
                value = prefactor*direct(tuple(range(starts[-1]))+
                                         tuple(starts[-1]+i for i in subset))
                check("retained chart", value*h**(len(subset)//2) ==
                      spin_sign*top*retained(subset))
            if m:
                check("inverse compression", A.inv() == eye(n)+x*M*R*M.T)
                Z = R*M.T*A
                check("chiral defect", (A+A.T)/2-A.T*A == m*x/(1-m)*Z.T*Z)
                Z0 = (eye(8)-M.T*M)*Z
                check("projection loss", (A+A.T)/2-A.T*A -
                      m/((1-m)*x)*(eye(n)-A).T*(eye(n)-A)
                      == m*x/(1-m)*Z0.T*Z0)
            else:
                check("massless defect", (A+A.T)/2 == A.T*A)
            if depth == 1:
                t = F(2, 5)
                P = W.T*W
                left = A+t*P*(eye(n)-A)
                Fdet = left.det()
                # B^2 = 1-tP. Expand the positive identity after congruence.
                H = eye(n)-t*P
                check("defect factorization", H.inv()-left.T*H.inv()*left ==
                      eye(n)-A.T*A+(eye(n)-A).T*(eye(n)-H)*(eye(n)-A))
                check("det step", 0 <= Fdet <= 1)
    check("zero controls run", counts["lost quartet"] > 0 and counts["massless defect"] > 0)


def tower():
    # A nonuniform probability and a decreasing gauge observation tower.
    probs = [Q(1+u*u, sum(1+j*j for j in range(32))) for u in range(32)]
    h = [Q(2*(u % 7)-4, 13) for u in range(32)]
    p = lambda X: sum(x*w for x, w in zip(X, probs))

    def project(X, k):
        def conditional(i):
            indices = range((i >> k) << k, ((i >> k)+1) << k)
            return (sum(probs[j]*X[j] for j in indices) /
                    sum(probs[j] for j in indices))
        return [conditional(i) for i in range(32)]

    T = [project(h, k) for k in range(6)]
    for i, j in product(range(6), repeat=2):
        check("tower", project(T[i], j) == T[max(i, j)])
    delta = [[x-y for x, y in zip(X, Y)] for X, Y in zip(T, T[1:])]
    for j, d in enumerate(delta):
        for degree in range(1, 10):
            check("linear drift", not any(project(
                [v**degree*x for v, x in zip(T[j+1], d)], j+1)))
            for x, v in zip(d, T[j+1]):
                bound = Q(degree*(degree-1), 2)*x*x
                check("Taylor", abs((v+x)**degree-v**degree-degree*x*v**(degree-1))
                      <= bound)
    sq = lambda X: p([x*x for x in X])
    check("square sum", sum(map(sq, delta)) == sq(T[0])-sq(T[-1]))
    check("maximal", sq(list(map(max, zip(*[list(map(abs, w)) for w in T]))))
          <= 4*sq(T[0]))
    for k in range(1, 9):
        weights = [Q((3*u+1) % 9, 13) for u in range(9)]
        value = sum(prod(weights[u] for u in ids)
                    for ids in combinations(range(9), k))
        check("radius", value <= sum(weights)**k/factorial(k))


if __name__ == "__main__":
    powers()
    masks()
    chain()
    body()
    tower()
    print(dict(counts))
    print("Joint thermal overlap:", sum(counts.values()), "exact checks passed")
