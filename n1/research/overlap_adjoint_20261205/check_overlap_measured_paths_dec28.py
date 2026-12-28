#!/usr/bin/env python3
"""Finite exact tests of the measured path estimates for issue 305.

Run with python3 -I -B -W error. No third-party libraries or network calls.
These are reproducible checks of finite claims. The limiting estimates and
their hypotheses are in the eight source texts, not inferred from examples.
"""

from collections import Counter
from fractions import Fraction as Q
from hashlib import sha1
from itertools import permutations, product
from math import prod
from pathlib import Path
import re


PINS = {
    "overlap_measured_networks_dec27.md": "87fce4392b9473174e14d323c690590e144650d0",
    "overlap_measured_endpoints_dec27.md": "95053738d7184cde5fc35e2dade4b754733fb6aa",
    "overlap_measured_nested_dec27.md": "907afb36d315d9771b3f07f3d11f3f81864091a0",
    "overlap_measured_rays_dec27.md": "d53fcc5eb5320dcacf0f04fe59bc8a1c1563ffb1",
    "overlap_measured_multipliers_dec27.md": "ab21819a453e1498cd014168078bfd910d1b83b1",
    "overlap_measured_contacts_dec27.md": "722cd93997c04c61405946de593c9824f0548f09",
    "overlap_measured_equation_dec27.md": "4176abbab4ec5cc80c06d387ef0397be6650cba0",
    "overlap_measured_limits_dec28.md": "d032ce9b9835b93611b90a7210eb0ed6f75eec35"
}
COUNT = Counter()


def check(test, condition):
    if not condition:
        raise AssertionError(test)
    COUNT[test] += 1


def sources():
    here = Path(__file__).resolve().parent

    def read(path, blob):
        raw = path.read_bytes()
        check("input blob", sha1(b"blob %d\0" % len(raw) + raw).hexdigest() == blob)
        return raw.decode()

    for name, digest in PINS.items():
        body = read(here / name, digest)
        refs = re.findall(r"^\* \[[^\]]+\]\(([^)]+)\)\s+\*\*([a-f0-9]{40})\*\*", body, re.M)
        check("number of local sources", len(refs) == body.count("\n* [") and len(refs) >= 10)
        for rel, pin in refs:
            read(here / rel, pin)
        check("paired display delimiters", body.count("$$") == 2*len(
            re.findall(r"^\$\$\n(?:(?!^\$\$)[^\n]*\n)+^\$\$$", body, re.M)))
        check("signed proof", "Signed by OpenAI Codex GPT-6 /root under Li Botao." in body)


def support():
    # Actual centered filters, with increasing order and nonuniform step ratios.
    for n in range(1, 6):
        for ratios in product((3, 9, 27), repeat=n):
            for changes in product((0, 1), repeat=n):
                J = [6 + sum(changes[:j+1]) for j in range(n)]
                span = sum((J[k]-1)*(L-1)*prod(ratios[k+1:]) for k, L in enumerate(ratios))
                H = prod(ratios)
                check("accumulated column displacement", span+H-1 <= J[-1]*(H-1))
                if n == 1:
                    check("four boxes can fail", span > 4*(H-1))
                if sum(changes[1:]) == 0:
                    check("sharp constant order support", span+H-1 == J[-1]*(H-1))


def sign(p):
    return (-1)**sum(i > j for k, j in enumerate(p) for i in p[:k])


def transpose(A):
    return tuple(zip(*A))


def mul(A, B):
    cols = transpose(B)
    return tuple(tuple(sum(x*y for x, y in zip(row, col)) for col in cols) for row in A)


def rotations():
    # The signed axis rotations form a finite subgroup of SO(3).
    # Its moments used below equal the corresponding adjoint Haar moments.
    G = [tuple(tuple(s[i]*int(j == p[i]) for j in range(3)) for i in range(3))
         for p in permutations(range(3)) for s in product((1, -1), repeat=3)
         if prod(s)*sign(p) == 1]
    check("rotation order", len(set(G)) == 24)
    for i, j in product(range(3), repeat=2):
        check("single occurrence", sum(g[i][j] for g in G) == 0)
    for i, j, k, l in product(range(3), repeat=4):
        check("common adjoint pair", sum(g[i][k]*g[j][l] for g in G)
              == 8*(i == j)*(k == l))
    for left, right in product(product(range(3), repeat=3), repeat=2):
        val = sum(prod(g[i][j] for i, j in zip(left, right)) for g in G)
        target = 4*sign(left)*sign(right) if len(set(left)) == len(set(right)) == 3 else 0
        check("triple volume tensor", val == target)
    for A, B in product(G, repeat=2):
        check("short suffix", mul(transpose(mul(A, B)), A) == transpose(B))
        check("reversal and repetition", mul(transpose(mul(A, B)), mul(A, B))
              == ((1, 0, 0), (0, 1, 0), (0, 0, 1)))
    # A path g overlaps the beginning of a through interval gh. Its far piece
    # h alone is free. The complete interval is replaced as ONE variable.
    for A, B in ((G[2], G[4]), (G[9], G[15])):
        def reads(g, v):
            return g, mul(A, v), mul(transpose(v), B), mul(mul(v, A), v)
        original = Counter(reads(g, mul(g, h)) for g, h in product(G, repeat=2))
        image = Counter(reads(g, v) for g, v in product(G, repeat=2))
        check("through variable including inverse", original == image)
        wrong = {(g, v, w) for g, v in product(G, repeat=2) for w in (v, mul(A, v))}
        check("a repeated variable is not independent", len(wrong) > len(original) == len(G)**2)
        check("opposite orders need not agree", mul(A, B) != mul(B, A))


def through():
    # Half-open axial lifts. A directed bond is indexed by its start.
    for D, n in ((1, 31), (2, 63), (3, 95)):
        for s in (-1, 1):
            for end in (0, n-1, n//2):
                def site(x):
                    return (end+s*x) % n
                def distance(x):
                    return min((x-end) % n, (end-x) % n)
                past = {site(-k) for k in range(1, n//2+1)}
                for start in range(-n+1, 0):
                    for stop in range(max(1-n, start+1), start+n+1):
                        if stop <= -D or min(distance(site(x)) for x in (start, stop)) <= 10*D:
                            continue
                        forward = {site(k) for k in range(D)}
                        interval = {site(k) for k in range(start, stop)}
                        check("periodic forward stretch", forward <= interval and not past & forward)
    # Proof of the refined exponent by records, independently of positions.
    for m in range(1, 7):
        opts = [tuple(v for v in range(-1, m) if v != i) for i in range(m)]
        for out in product(*opts):
            remaining = set(range(m))
            while True:
                new = remaining & {out[x] for x in remaining}
                if new == remaining:
                    break
                remaining = new
            removed, cycles = m-len(remaining), []
            while remaining:
                start = x = min(remaining)
                length = 0
                while x in remaining:
                    length += 1
                    remaining.remove(x)
                    x = out[x]
                check("a residue is a cycle", x == start and length >= 2)
                cycles.append(length)
            for q4 in (0, 1):
                actual = (10-q4)*removed+sum(10*l-16-q4*(l-1) for l in cycles)
                minimum8 = m*(4-q4)+(m % 2)*(16-q4)
                check("witness exponent in eighths", 2*actual >= minimum8)
    for length in range(2, 6):
        for sides in product((1, 3, 9, 27, 81), repeat=length):
            check("cycle at smallest width", min(sides)**4 <= prod(sides)**2)


def ternary(start, end, width):
    """Vertices of a descending, outward, four-dimensional tree path."""
    v = list(start)
    vertices = [start]
    while width > 1:
        width //= 3
        for axis in range(4):
            for _ in range(((end[axis]-v[axis])//width)*width):
                v[axis] += 1
                vertices.append(tuple(v))
    return vertices


def tree():
    paths = {z: ternary((0,)*4, z, 9) for z in product(range(9), repeat=4)}
    for z, path in paths.items():
        check("ternary length", path[-1] == z and len(path) == 1+sum(z))
        check("every vertex determines its prefix", all(paths[v] == path[:k+1]
                                                         for k, v in enumerate(path)))
        for b in (1, 3, 9):
            v = tuple(x-x % b for x in z)
            check("common shorter cell", path[sum(v):] == ternary(v, z, b))
    # Check every point in a slice of varying first and fourth coordinates.
    # The time run at digit d is tested as a half-open interval of integers.
    for full, place, P in ((81, 9, 2), (243, 27, 4)):
        for width in (1, 3, 9, 27, 81, 243):
            if width > full:
                continue
            for x in range(6*place, full):
                for t in range(6*place, full):
                    low, high = t-4*place, t-3*place
                    for shift in (0, P):
                        if (x-shift) % place == 0:
                            continue
                        h, safe = width, True
                        while h > 1:
                            h //= 3
                            run_lo = t - t % (3*h)
                            run_hi = t - t % h
                            if x-x % h == x-shift and max(low, run_lo) < min(high, run_hi):
                                safe = False
                        check("tree misses moving time interval", safe and 0 <= low < high <= t-shift)


def rounded(num, den):
    # All choices allowed at a tie. The physical tie rule picks one of them.
    return range(-((den-2*num)//(2*den)), (2*num+den)//(2*den)+1)


def rays():
    for n in range(5, 42):
        for anchor in range(-2*n, 2*n+1):
            for end in range(-3, 4):
                for other in (end-2, end-1, end+1, end+2):
                    for shift in (0, 1):
                        # Anchor on an integer or halfway between two sites.
                        def values(x, r):
                            return set(rounded(r*(2*anchor+shift)+(n-r)*2*x, 2*n))
                        check("last two divisions resolve the endpoint",
                              any(not values(end, r) & values(other, r) for r in (1, 2)))
    for n in (7, 9, 12):
        for step in range(1, n+1):
            for other in range(1, n+1):
                if other == step:
                    continue
                for earlier in (0, 1):
                    k, l = step-earlier, other-earlier
                    for anchor, second in ((-7, 4), (2, 14), (4, -1), (0, 0)):
                        for offset in (-3, 0, 2):
                            # The matching values lie in one transverse slab.
                            hits = []
                            for x in range(-20, 21):
                                U = (n-k)*anchor+k*x
                                V = (n-l)*second+l*(x+offset)
                                if set(rounded(U, n)) & set(rounded(V, n)):
                                    hits.append(x)
                                    check("unequal division line",
                                          abs((k-l)*x+(n-k)*anchor-(n-l)*second) <= n+abs(l*offset))
                            if hits:
                                check("width of matching slab",
                                      (max(hits)-min(hits))*abs(k-l) <= 2*n)
    # Two exact interior points beside a line in a coordinate plane.
    for i, j in ((2, 3), (3, 7), (4, 8)):
        for e, f in product(range(-7, 8), repeat=2):
            left = Q(j*e-i*f, j-i)
            right = Q((10-i)*f-(10-j)*e, j-i)
            check("extrapolate a transverse error", max(abs(left), abs(right)) <= 20*max(abs(e), abs(f)))


def powers():
    odd = Q(3, 2)-Q(1, 10**6)
    half = Q(1, 2)
    for m in range(65):
        count = Q(3*m, 8)+Q(15*(m % 2), 8)
        for j in range(m+1):
            i = m-j
            if m:
                check("projected tree paths", m*half+2*(m % 2)+Q(5*j, 4)-(i % 2)*half >= 1)
                value = count+Q(3*j, 2)-1
                check("linear loss exception", (value <= 0) == (m == 2 and j == 0))
            check("gauge near cost", count+Q(3*j, 2)-Q(3, 4)+odd*(i % 2 == 0) >= odd-Q(3, 4))
        for slots in (1, 3):
            for k in range(1, min(slots, m)+1):
                for p in range(k+1):
                    for j in range(m-k+1):
                        i = m-k-j
                        if p <= 1:
                            value = count-p-half+Q(3*j, 2)+odd*((slots-k+i) % 2)
                            check("at most one direct equation", value >= Q(1, 4))
                        elif k == 2:
                            left = m-k
                            value = (Q(3*left, 8)+Q(15*(left % 2), 8)
                                     -Q(3, 2)+Q(3*j, 2)+odd*((1+i) % 2))
                            check("critical pair isolated", value >= Q(1, 4) if left else value == -Q(1, 10**6))
                        else:
                            check("three constrained positions", Q(15, 2)-p-half-4 == 3-p >= 0)
    check("last exceptional power", Q(3, 4)+half-1 == Q(1, 4) > Q(1, 5))
    check("cover exponent", Q(4, 3)-Q(2, 5) == Q(14, 15) < 1)
    check("short charged gain", 3-half-4+Q(7, 2) == 2)
    for n, d, start in product((1, 3, 9, 27), (1, 3, 9), (32, 96)):
        M = n*n
        a = Q(1, start*M)
        V = (d/a)**4
        check("double-hit exact prefactor", a**3*n*V/n**3 == d**4*start)
        check("triple exact prefactor", V**2*a**9/a == d**8)
    check("slab count slope", Q(3, 4)*3-Q(1, 4) == 2)
    for y in range(2, 100):
        h = 1
        while h < y**20:
            h *= 3
        check("room on finer grid", y**20 <= h < 3*y**20 and 2*y**14 < h)


def order():
    # Exterior coefficients are read by increasing words of annihilators.
    # A creation on the input moves past the output test from its right.
    def insert(mask, j, left):
        if mask & (1 << j):
            return 0, mask
        cross = (mask & ((1 << j)-1)) if left else (mask >> (j+1))
        return (-1)**cross.bit_count(), mask | (1 << j)

    for mask in range(32):
        n = mask.bit_count()
        for labels in product(range(5), repeat=3):
            # The first route acts with the adjoints directly on Fock basis vectors.
            a = b = mask
            fock = 1
            exterior = (-1)**(n*(n-1)//2)
            for j in reversed(labels):
                sa, a = insert(a, j, True)
                sb, b = insert(b, j, False)
                fock *= sa
                exterior *= sb
            m = a.bit_count()
            check("adjoints multiply on the right", a == b and
                  (-1)**(m*(m-1)//2)*fock == exterior)
    for n in range(1, 7):
        # Moving odd placeholders through the slots of their ordered shifts.
        word = [slot for j in range(n) for slot in (j, j+n)]
        check("ordered shift sign", sign(word) == (-1)**(n*(n-1)//2))
        if n == 3:
            check("cubic double reversal", sign(word) == -1 and -sign(word) == 1)
    # Central difference product correction on anti-periodic samples.
    for n, h in product((4, 8, 16), (1, 3, 9)):
        f = [(-1)**j*(2*j+3) for j in range(n)]
        g = [2-j**2 for j in range(n)]
        F = [int(min(j, n-j) >= 2) for j in range(n)]

        def D(v, i):
            return Q((v[i+1] if i+1 < n else -v[0])-(v[i-1] if i else -v[-1]), 2*h)

        u = [x*p for x, p in zip(f, F)]
        check("anti-periodic summation by parts",
              not sum(u[i]*D(g, i)+D(u, i)*g[i] for i in range(n)))
        for i in range(n):
            v = [(t-F[i])*x for t, x in zip(F, f)]
            check("derivative of the entire cutoff product", D(u, i) == F[i]*D(f, i)+D(v, i))


def readings():
    # Mixed signs, unnormalized histories and a zero vacuum reading.
    for weights in product((1, 2, 3), repeat=4):
        empty = (0, 1, 5, 8)
        for shift in range(13):
            numer = denom = total = 0
            for position in range(5):
                for h, wt in enumerate(weights):
                    v = (3*position-2*h+shift) % 11
                    y = (-1)**h*(shift-2*h)
                    numer += wt*abs(y)*empty[h]*v
                    denom += wt*empty[h]*y*y
                    total += wt*empty[h]*v*v
            check("common empty reading", numer*numer <= denom*total)
    # Keep the six trace weights symbolic up to the last summation.
    for u, v, k in product(range(-5, 6), range(-3, 4), (1, 3, 5)):
        if not v or 2*u == v:
            continue
        r = Q(2*k, 2*u-v)
        first = [1, -1, 2, 3, -7, Q(u, k)+1]
        second = [-1, 0, 1, -2, 4, Q(v, k)-2]
        check("normalization data", sum(first) == Q(u, k)-1 and sum(second) == Q(v, k))
        sharp = [-r*(b-c*Q(1, 2)) for b, c in zip(first, second)]
        trace = [k*c/Q(v) for c in second]
        check("unmodified velocity", sum(sharp)+1 == r and sum(trace) == 1)
        check("finite current change", (sum(sharp)+1+1-r, -sum(trace)+1) == (1, 0))


if __name__ == "__main__":
    for run in (sources, support, rotations, through, tree, rays, powers, order, readings):
        run()
    for name, n in sorted(COUNT.items()):
        print("PASS", name, n)
    print("PASS", sum(COUNT.values()), "checks in", len(COUNT), "groups")
