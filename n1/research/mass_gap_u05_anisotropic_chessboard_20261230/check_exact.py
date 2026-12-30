"""Independent finite checks for the strip, scalar and operator arguments.

Use python3 -I -B -W error check_exact.py. All matrices are real over
the rationals. Their adjoint is transpose. The two-by-two trace tests
are examples of reflection forms, with no assertion about a lattice law.
"""

from collections import Counter
from fractions import Fraction as Q
from itertools import product
from math import ceil, prod
from random import Random

counts = Counter()


def verify(label, statement):
    if not statement:
        raise AssertionError(label)
    counts[label] += 1


# Row-major 2 by 2 matrices and column vectors.
I = (1, 0, 0, 1)


def adj(A):
    a, b, c, d = A
    return (a, c, b, d)


def mul(A, B):
    a, b, c, d = A
    x, y, z, t = B
    return (a*x+b*z, a*y+b*t, c*x+d*z, c*y+d*t)


def act(A, v):
    x, y = v
    a, b, c, d = A
    return (a*x+b*y, c*x+d*y)


def norm2(v):
    return sum(x*x for x in v)


def dot(x, y):
    return sum(a*b for a, b in zip(x, y, strict=True))


def word(matrices):
    value = I
    for A in matrices:
        value = mul(value, A)
    return value


def trace(A):
    return A[0]+A[3]


def subtract(A, z):
    a, b, c, d = A
    return (a-z, b, c, d-z)


def ring():
    # Same price for the two orientations of each tag. Work with
    # squared traces, then raise to the period to remove every root.
    F = (2, -1, 3, 0)
    G = (1, 2, -2, 1)
    H = (0, 1, 0, 0)
    library = (F, adj(F), G, adj(G), H, adj(H), I, I)

    def read(x):
        return trace(word(library[j] for j in x))

    def reflect(x):
        return tuple(j ^ 1 for j in reversed(x))

    rng = Random(1047)
    failed_plain = failed_reverse = failed_basis = False
    for half in (1, 2, 3, 4, 5, 7):
        n = 2*half
        prices = []
        for tag in range(4):
            price = max(read([2*tag+b for b in u])**2 for u in product(range(2), repeat=n))
            verify("positive tag price", price > 0)
            prices.append(price)
        verify("empty strip, normalized price one", prices[3] == 4)
        if half <= 3:
            samples = product(range(4), repeat=n)
        else:
            samples = (tuple(rng.randrange(8) for _ in range(n)) for _ in range(2000))
        for x in samples:
            a, b = x[:half], x[half:]
            z = read(x)
            t = z*z
            verify("cyclic reading", read(x[1:]+x[:1]) == z)
            verify("reflection involution", reflect(reflect(x)) == x)
            p, q = read(a+reflect(a)), read(reflect(b)+b)
            verify("matrix reflection forms", p >= 0 and q >= 0)
            verify("reflection inequality", t <= p*q)
            verify("weighted strip product", t**n <= prod(prices[i//2] for i in x))
            failed_plain |= t > read(a+a)*read(b+b)
            failed_reverse |= t > read(a+a[::-1])*read(b[::-1]+b)
            failed_basis |= t**n > prod(read([2*(i//2)]*n)**2 for i in x)
    verify("doubling without reflection fails", failed_plain)
    verify("reversal without adjoint fails", failed_reverse)
    verify("one orientation price can fail", failed_basis)

    # Equality case in the maximization proof. A word with initial
    # run k yields a doubled run min(2*k,n) through the reflected seam.
    for half in range(1, 31):
        for k in range(1, 2*half+1):
            x = (0,)*k + (3,)*(2*half-k)
            z = x[:half] + reflect(x[:half])
            cut = min(k, half)
            y = z[-cut:]+z[:-cut]
            verify("run straddles the seam", all(j//2 == 0 for j in y[:2*cut]))
            verify("strict extension or monochrome", 2*cut > k or k == 2*half)


def signs():
    # A crossed prefix picks up the spin sign before the graded
    # reordering. Its parity is not the length of the prefix.
    witness = False
    for n in range(1, 10):
        for w in product((0, 1), repeat=n):
            if sum(w) % 2:
                continue
            for m in range(n+1):
                i = sum(w[:m])
                j = sum(w[m:])
                sign = (-1)**(i+i*j)
                witness |= (-1)**(m+i*j) < 0
                verify("AP seam for an even word", sign == 1)
    verify("sign by length fails", witness)


def masks():
    # Two different initial scalar prescriptions and noncommuting slots.
    rows = ((3, 2, -1, 1), (1, 0, 4, -2), (0, -2, 1, 2))
    rho = ((3, 1, 0, 1), (1, -1, 0, 3))
    witness = False
    for k in range(6):
        for ids in product(range(3), repeat=k):
            bits = list(product((0, 1), repeat=k))
            raw = tuple(rows[i] for i in ids)
            results = []
            for j, state in enumerate(rho):
                def read(B, state=state):
                    return Q(trace(mul(state, B)), trace(state))

                centered = tuple(subtract(B, read(B)) for B in raw)
                exact = read(word(centered))
                witness |= exact != read(word(reversed(centered)))
                shifts = tuple(Q(i-3, j+1) for i in ids)
                moved = tuple(subtract(A, z) for A, z in zip(raw, shifts, strict=True))
                error = tuple(map(read, moved))
                keep = []
                total = 0
                for b in bits:
                    amount = read(word(A for i, A in enumerate(moved) if b[i]))
                    keep.append(amount)
                    total += amount*prod(-z for i, z in enumerate(error) if not b[i])
                verify("ordered exact means", total == exact)
                M = max(map(abs, keep))
                verify("one volume factor for all masks",
                       abs(total) <= M*prod(1+abs(z) for z in error))
                results.append((total, keep, error))
            a, b = results
            M = max(abs(y) for t in results for y in t[1])
            eta = max(abs(x-y) for x, y in zip(a[1], b[1], strict=True))
            verify("asymmetric comparison", abs(a[0]-b[0]) <= eta*(1+2*M)**k)
    verify("sorting after deletion fails", witness)


def geometry():
    bad_floor = bad_volume = False
    for a in (Q(1, 5), Q(1, 2), Q(1), Q(7, 5)):
        for ell_cells in (4, 7, 10, 17, 31):
            ell = 2*ell_cells*a
            if ell <= 6:
                continue
            for eps in (Q(1), Q(3, 4), Q(2, 3), Q(2, 7), Q(1, 9), Q(1, 17)):
                count = ceil(ell/(2*eps))
                s = ell/(2*count)
                delta = eps-s
                verify("inner delay", 3*eps/4 <= s <= eps and delta >= 0)
                verify("exact timing", 2*s*count == ell)
                verify("face and interior margin", s-eps/2 >= eps/4 and 2*s-eps >= eps/2)
                bad_floor |= ell/(2*int(ell/(2*eps))) > eps
                # Inspect the central gap on both sides of the insertions.
                for n in (1, count, 2*count, 3*count):
                    left, right = s, (2*n-1)*s
                    verify("shifted initial time", -s-delta == -eps and s+delta == eps)
                    verify("symmetric ends", 2*n*s-right == left and -2*n*s+right == -left)
                    for x in (left, right, -left, -right):
                        z = int((-x)//a)
                        verify("floor for negative and positive centers", -a < x+a*z <= 0)
                for width_cells in (13, 17, 43):
                    R = 2*width_cells*a
                    d = 2*width_cells*ell
                    it, ix = 2*width_cells, 2*ell_cells
                    verify("commensurate widths", d == ell*it == R*ix)
                    # Use logarithms of positive factors. The volume
                    # payment at each occupied temporal strip is ell*R^3.
                    verify("charge the occupied cells", d**4 == it*ix**3*ell*R**3)
                    verify("per-field volume is bounded", ell*R**3 <= 2*count*R**3)
                    bad_volume |= ell**4 > 2*count*R**3
                    for fills in (0, 1, 4):
                        pads = width_cells-fills-1
                        verify("symmetric padding", -d/2+pads*ell == -(fills+1)*ell
                               and 2*(pads+fills+1) == it)
                        verify("two outer prices only",
                               2*ell**4+2*fills*ell*R**3
                               <= 2*ell**4+4*fills*count*R**3)
    verify("a floor can give negative exterior delay", bad_floor)
    verify("one common cube loses uniformity", bad_volume)


def superpositions():
    # A finite semigroup T(r) whose natural parameter is exp(-t).
    # The sandwich O_s = T(s) A T(s) has actual adjoint T(s) A* T(s).
    # Repeated application is tested on superpositions before squaring.
    states = ((1, 0), (1, 3), (-2, 1))
    Ts = ((Q(1, 2), 0, 0, Q(2, 3)), (Q(3, 5), 0, 0, 1))
    bad = False
    for T, D, A in product(Ts, Ts, ((4, -2, 0, 1), (0, 5, 0, 0), (2, 0, 1, -3))):
        O = word([T, A, T])
        ot = word([T, adj(A), T])
        verify("adjoint order", adj(O) == ot)
        verify("delayed sandwich", word([D, O, D]) == word([mul(T, D), A, mul(T, D)]))
        for coeffs in product((-2, 0, 1), repeat=3):
            v = tuple(sum(c*u[i] for c, u in zip(coeffs, states, strict=True)) for i in (0, 1))
            w = act(D, v)
            verify("translation contracts the state", norm2(w) <= norm2(v))
            for u in states:
                verify("matrix element is unchanged",
                       dot(act(D, u), act(O, w)) == dot(u, act(word([D, O, D]), v)))
                verify("Cauchy including the null state",
                       dot(u, act(O, w))**2 <= norm2(u)*norm2(act(O, w)))
            squares = [norm2(w)]
            wrong = [norm2(w)]
            z = w
            for k in range(12):
                w = act((O, ot)[k % 2], w)
                squares.append(norm2(w))
                z = act(O, z)
                wrong.append(norm2(z))
            for j in range(11):
                verify("log convex alternating product", squares[j+1]**2 <= squares[j]*squares[j+2])
                bad |= wrong[j+1]**2 > wrong[j]*wrong[j+2]
    verify("nonalternating powers fail", bad)


def windows():
    # Check the support/weight estimate in rational coordinates.
    # We need neither derivatives nor evaluation of the smooth cutoff here.
    rng = Random(812)
    for a in (Q(1, 8), Q(1, 2), Q(1), Q(7, 2)):
        for _ in range(150):
            i = tuple(rng.randint(-12, 12) for j in range(4))
            y = tuple(a*j for j in i)
            x = tuple(z+a*Q(rng.randint(-10, 10), 10) for z in y)
            # Every coordinate is within a, so every point is in the
            # closed ball of radius 2a. Work with squared norms only.
            weight = prod((1+abs(j))**2 for j in i)
            scale = max(1, norm2(x))
            verify("eight powers cover four squared weights", weight <= (3+1/a)**8*scale**4)
            shift = (0, *(-z for z in y[1:]))
            shifted = tuple(u+v for u, v in zip(x, shift, strict=True))
            verify("spatial shift preserves time", shifted[0] == x[0])
            verify("return to transverse strip", max(map(abs, shifted[1:])) <= a)
    for M in range(1, 9):
        line = tuple(Q(1, (1+abs(i))**2) for i in range(-M, M))
        verify("4D sum factors", sum(prod(row) for row in product(line, repeat=4)) == sum(line)**4)
        verify("line has a size-independent sum", sum(line) < 3)


if __name__ == "__main__":
    ring()
    signs()
    masks()
    geometry()
    superpositions()
    windows()
    for group in sorted(counts):
        print(f"{counts[group]:6}  {group}")
    print(f"PASS {sum(counts.values())} exact checks in {len(counts)} groups")
