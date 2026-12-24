"""Exact finite checks on the compact one-step estimates, #305.

Li Botao, operator. OpenAI Codex GPT-6 /root, 24 December 2026 UTC.
No check here proves summability or the uniform bounds.
"""
from collections import Counter
from fractions import Fraction as Q
from functools import cache
from itertools import combinations, product
from math import factorial

from sympy import I, Matrix, Rational as F, diag, eye, kronecker_product as kron, zeros

counts = Counter()


def check(what, claim):
    if not claim:
        raise AssertionError((what, counts[what]))
    counts[what] += 1


def budgets():
    m = 4096*(1+240*(4*144)**2)
    check("reserve", m == 326149083136)
    d = Q(1, 2)
    for target in (Q(1, 40*m), Q(1, 800*m*m)):
        d = d/(10*m)/2
        check("reserve", d == target)
    for k in range(4, 49):
        p = 10**6*factorial(k+1)
        check("residual exponent", 20*(k+3)**2+101*(k+3)**2+122 <
              1000*(k+4)**2)
        for R, r, price, s, u, incoming in (
                (p**100, p**60, p**24, Q(1, p**4), Q(1, p**30),
                 72*Q(1, p**111)),
                (p**8, p, 0, Q(1, p**8), Q(1, p**12), Q(1, 4*p**29))):
            test = s+3*u
            check("support slack", test*p**2 <= Q(1, 4))
            check("source slack", 2*p*Q(1, p**110) < u/1000)
            check("seed split", p**3*(1+r*r)+p*price <= Q(R*R, 8*p))
            # exp(-x) <= 2/x^2, e < 3
            seeds = 6*p*2*Q(8*p, R*R)**2
            wick = (p*(Q(r, p**128)+Q(1, p**256)) if price else
                    p*(Q(r, p**60)+Q(1, p**120)))
            check("primitive sum", 2*(incoming+2*Q(1, p**109)+seeds+
                                      wick+Q(1, p**100)) < u/4)
        check("inherited omissions", p**17+p**3*(1+p**2) < p**24)
        check("inherited support", test*p < Q(1, p**4))
    for b in (3, 9):
        check("hard three-vector count", 4*b**4-4-(b**4-1) == 3*(b**4-1))
        check("lifted slope", Q(1, 4)/(1+Q(b-1, 4))**2 >= Q(1, 36))


def gamma_matrices():
    return (
        Matrix([[0, 0, 0, -I], [0, 0, -I, 0], [0, I, 0, 0], [I, 0, 0, 0]]),
        Matrix([[0, 0, 0, -1], [0, 0, 1, 0], [0, 1, 0, 0], [-1, 0, 0, 0]]),
        Matrix([[0, 0, -I, 0], [0, 0, 0, I], [I, 0, 0, 0], [0, -I, 0, 0]]),
        Matrix([[0, 0, 1, 0], [0, 0, 0, 1], [1, 0, 0, 0], [0, 1, 0, 0]]))


def full_spin_color():
    # All hard link directions. Compression is between normalized constants.
    J = Matrix([[0, 1], [-1, 0]])
    C = kron(diag(-J, J), eye(3))
    chir = kron(diag(1, 1, -1, -1), eye(3))
    for b, g in product((3, 9), gamma_matrices()):
        loss = zeros(12)
        for i in range(3):
            T = zeros(3)
            j, k = (i+1) % 3, (i+2) % 3
            T[k, j], T[j, k] = 2, -2
            wilson = (kron(g-eye(4), T)-kron(-g-eye(4), T))/2
            check("Wilson variation", wilson.H == -wilson)
            # derivative of half polar at -1, multiplied by b and V_b
            A1 = (wilson-wilson.H)/(4*b**3)
            check("single link", A1 == kron(g, T)/(2*b**3))
            check("charge", A1.T*C == C*A1)
            check("chirality", chir*A1*chir == A1.H)
            loss += A1.H*A1
        check("all directions", loss == F(2, b**6)*eye(12))
        # Cross-check the quadratic coefficient for an exact circle family
        # A(t)=Y(t)(1+(c_b+1/b)Y(t))^-1 with skew-Hermitian Y(t)=t A1.
        s = F(b+1, 2*b)
        A2 = -s*A1*A1
        check("variance", A2+A2.H == 2*s*A1.H*A1)
    # The transverse-zero sector retains both time gamma eigenvalues.
    # T is the fine time shift, z its holonomy per coarse cell.
    for b, sign, m, z in product((3, 9), (-1, 1),
                                  (F(0), F(1, 101), F(1, 2), F(1)), (1, -1)):
        T, dT = zeros(b), zeros(b)
        for j in range(b-1):
            T[j, j+1] = 1
        T[b-1, 0], dT[b-1, 0] = z, z
        if sign == 1:
            T, dT = T.T, -dT.T
        D = m*eye(b)+(1-m)*(eye(b)-T)/2
        derivative = -(1-m)*dT/2   # derivative divided by i
        U = Matrix.ones(b, 1)
        P = U*U.T/b
        c, t = F(b-1, 2*b), F(2, b-1)
        G = (D+t*P).inv()
        A = (1-t*(U.T*G*U)[0]/b)/c
        dA = t*(U.T*G*derivative*G*U)[0]/(c*b)
        check("thermal lift", A >= 0)
        if z == 1:
            check("mass reading", A == b*m/(1+b*c*m))
            check("kinetic reading", dA == sign*(1-m)/(2*(1+b*c*m)**2))
        else:
            # Uniform spatial data and temporal momentum pi. All b time aliases.
            direct = c+(U.T*D.inv()*U)[0]/b**2
            check("thermal aliases", A*direct == 1)
        if m == 0:
            check("circle real part", A == (c+F(1, b))*A**2)


def bridge():
    # Full charge on 4 spin by 3 color. Two sites at the earlier level,
    # one later. A rational rotated coisometry exercises both subspaces.
    J = Matrix([[0, 1], [-1, 0]])
    C = kron(diag(-J, J), eye(3))
    C3 = diag(C, C)
    O = kron(eye(4), Matrix([[3, -4, 0], [4, 3, 0], [0, 0, 5]])/5)
    W = (3*eye(12)).row_join(4*O)/5
    P = W.T*W
    check("coisometry", W*W.T == eye(12) and C*W == W*C3)
    # For rational calculation only, represent the intermediate field by
    # u=sqrt(3) chi_3. Write x=Q3 lambda, y=chi_9 and e an odd tag on u.
    # Exponent is (u-x)^T C3 (u-x)/2 + 3(y-Wu/3)^T C(y-Wu/3)/2 + e^T u.
    A = C3*(eye(24)+P/3)
    B = Matrix.vstack(-C3, -C*W, eye(24))
    direct = diag(C3, 3*C, zeros(24))+B*A.inv()*B.T
    diff = (-W/3).row_join(eye(12))
    cen = (eye(24)-P/4).row_join(3*W.T/4)
    expected = (F(9, 4)*diff.T*C*diff).row_join(-cen.T)
    expected = expected.col_join(cen.row_join((eye(24)-P/4)*C3.inv()))
    for i, j in product(range(60), repeat=2):
        check("ordered bridge", direct[i, j] == expected[i, j])
    check("bridge Pfaffian square", A.det() == F(4, 3)**12)
    check("common contact", expected[-24:, -24:] != C3.inv())
    for h, k in product((1, 3, 9), repeat=2):
        # Multiply each scalar by sqrt(hk) for this rational comparison.
        birth = sum(v for v in (1, 3) if v < min(h, k))
        check("axial subtraction", birth+1 == F(min(h, k)+1, 2))


def pairing_sum():
    for n in (4, 7, 10, 12):
        base = tuple(range(n))
        for profile in range(3):
            weights = [Q((i*i+5*profile*i+3*profile) % 13, 7) for i in base]

            def kernel(i, j):
                d = abs(i-j)
                return Q(1, 2**min(d, n-d))

            @cache
            def maximum(indices):
                if not indices:
                    return Q(1)
                i = indices[0]
                return max(kernel(i, indices[j])*maximum(indices[1:j]+indices[j+1:])
                           for j in range(1, len(indices)))

            square = sum(w*w for w in weights)
            total = sum(weights[i]*weights[j]*kernel(i, j) for i, j in product(base, repeat=2))
            check("row square bound", total <= 3*square)
            for l in range(n//2+1):
                integrated = Q()
                for slots in combinations(base, 2*l):
                    value = maximum(slots)
                    for i in slots:
                        value *= weights[i]
                    integrated += value
                check("pairing factorial", integrated <= total**l/(2**l*factorial(l)))
            maximum.cache_clear()


if __name__ == "__main__":
    budgets()
    full_spin_color()
    bridge()
    pairing_sum()
    print(dict(sorted(counts.items())))
    print("exact assertions", sum(counts.values()))
