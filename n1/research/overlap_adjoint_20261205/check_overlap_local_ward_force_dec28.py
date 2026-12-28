#!/usr/bin/env python3
"""Exact finite checks for the additional one-insertion estimates, issue 305.

Run with python3 -I -B -W error. Standard library only.
There is no numerical inference about the infinite-volume limit.
"""

from collections import Counter
from fractions import Fraction as Q
from hashlib import sha1
from itertools import combinations, permutations, product
from math import factorial, prod
from pathlib import Path
import re


PINS = {
    "overlap_local_ward_force_dec28.md": "5c22572432142aa9d4785edaaae6d5d1390c8807",
    "overlap_local_ward_curvature_paths_dec28.md": "151334623f3acf48507d995828297f12dbb144bb",
    "overlap_local_ward_curvature_pairs_dec28.md": "d822a111342b8fb3abadd5dc4c1e28337bb57624",
    "overlap_local_ward_coefficients_dec28.md": "5f5045f046215936ef2077bd1f3862057f91c112"
}
COUNT = Counter()


def check(name, condition):
    if not condition:
        raise AssertionError(name)
    COUNT[name] += 1


def sources():
    here = Path(__file__).resolve().parent

    def read(path, pin):
        raw = path.read_bytes()
        check("source", sha1(b"blob %d\0" % len(raw) + raw).hexdigest() == pin)
        return raw.decode()

    for name, pin in PINS.items():
        body = read(here / name, pin)
        refs = re.findall(r"\[.*?\]\(([^)]+\.md)\)\s+\*\*([0-9a-f]{40})\*\*", body)
        ext = body.count(".md),\nblob **")
        check("local citations", len(refs) >= 10 and len(refs)+ext == body.count(".md)"))
        for rel, value in refs:
            read(here / rel, value)
        check("display pairs", body.count("$$") == 2*len(re.findall(
            r"^( *)\$\$\n(?:(?!^ *\$\$)[^\n]*\n)+^\1\$\$$", body, re.M)))
        check("authorship", "Signed by OpenAI Codex GPT-6 /root under Li Botao." in body)


def scale(c, v):
    return tuple(c*x for x in v)


def add(u, v):
    return tuple(x+y for x, y in zip(u, v))


def dot(u, v):
    return sum(x*y for x, y in zip(u, v))


def transport():
    # Noncommuting physical transport. The clover elimination is done
    # before application of the inverse ordered product.
    for k in range(1, 12):
        def step(v, i, sign):
            u = list(v)
            u[i] += sign*(i+k)*v[(i+1) % 5]
            return tuple(u)

        for source in product((-2, 0, 3), repeat=5):
            for area in (1, 4):
                clover = (2*k+area, 3, -4, 1, Q(2*k+1, 2*k))
                alpha = source[4]/clover[4]
                extra = add(source, scale(-alpha, clover))
                check("third field entry", extra[4] == 0)
                vector = add(scale(alpha, clover), extra)
                for i in reversed(range(5)):
                    vector = step(vector, i, 1)
                for i in range(5):
                    vector = step(vector, i, -1)
                check("same transported force", vector == source)
                if source[4] and area == 4:
                    check("wrong area coefficient", scale(alpha/area, clover)[4] != source[4])
    # Compare the three trace readings with the actual force identities.
    for entries in product(range(-1, 2), repeat=6):
        total = sum(entries)
        if not total:
            continue
        ell = tuple(Q(x, total) for x in entries)
        force, collar, overlap = ell[2], ell[3], ell[5]
        wilson = -overlap-collar
        w = collar
        clover = wilson-force
        check("trace sum", sum(ell) == 1)
        check("total Wilson plus collar", wilson+w == -overlap)
        check("clover minus Wilson", clover-wilson == -force)
        if collar:
            check("wrong collar sign", wilson-w != -overlap)
    for top, slope in product(range(6, 24), (Q(1, 7), Q(2, 3), Q(5, 2))):
        bare = top-2*slope
        g2 = 4/bare
        check("bare coupling and Hessian", bare*g2 == 4 and 1+slope*g2/2 == top/bare)


def cycles():
    # Units are eighths of a power of a. A is an arbitrary tree
    # G is a positive-width grid, Y a six-run clover, R a ray.
    for n in range(2, 8):
        for word in product("AGYR", repeat=n):
            power = 4*(n-word.count("Y"))
            first = word.index("A") if "A" in word else 0
            kept = [word[(i+1) % n] for i in range(n) if i != first]
            wide = sum(x != "A" for x in word)
            # Use h_min^4 times the two smallest inverse squares.
            # If n>=3, all prescribed wide widths left over contribute 2.
            extra = 16*min(n-2, wide)
            value = power-2*kept.count("R")+extra
            check("nonnegative cycle", value >= 0)
            if "Y" in word and n >= 3:
                check("long clover cycle", value >= 16+2*(n-word.count("Y")))
            if n == 2 and "Y" in word:
                check("reciprocal clover", value >=
                      (0 if word == ("Y", "Y") else 2 if "R" in word else 4))
            if "Y" not in word:
                check("old cycle", value >= 2*(n+1))
    # Dynamic minimum for non-Y paths including arbitrary disjoint two-cycles.
    costs = [0]
    for m in range(1, 65):
        costs.append(min([3+costs[m-1]]+[2*(b+1)+costs[m-b] for b in range(2, m+1)]))
        for p in range(m+1):
            exponent = 4*p+costs[m-p]
            if m >= 3:
                check("mixed gauge near", exponent-6 >= 2)
            if p and m-p >= 2:
                check("ray cycle beside mixed pair", 4*p+6 >= 10)
    check("fixed other rays", Q(2)-Q(1, 4)+Q(5, 2)-4+Q(9, 4) == Q(5, 2))
    for n in range(1, 9):
        for pair_widths in product((1, 3, 9, 27), repeat=2):
            h = min(pair_widths)
            check("square weight", h**4 <= prod(w**2 for w in pair_widths))
            check("short-cell deletion", min(h**4, n)**2 <= h**4*n)


def sign(perm):
    return (-1)**sum(i > j for p, j in enumerate(perm) for i in perm[:p])


def rotations():
    group = [(p, s) for p in permutations(range(3))
             for s in product((1, -1), repeat=3) if sign(p)*prod(s) == 1]
    check("proper signed rotations", len(group) == 24)
    for values in product(range(-1, 2), repeat=6):
        u, v = values[:3], values[3:]
        for i, j in product(range(3), repeat=2):
            inv = Q(sum(s[i]*u[p[i]]*s[j]*v[p[j]] for p, s in group), len(group))
            check("one shared rotation", inv == Q(dot(u, v)*(i == j), 3))
            if i == j and dot(u, v):
                check("independent resampling fails", inv != 0)
    for n in range(8):
        def matchings(count):
            return 1 if count == 0 else (count-1)*matchings(count-2)
        check("unordered pairs", factorial(2*n)//(2**n*factorial(n)) == matchings(2*n))

def runs(c, v, P):
    x, y, z, t = (i-j for i, j in zip(v, c))
    lengths = (y, z, max(x-P, 0), max(t-P, 0), min(x, P), min(t, P))
    pos, segments = list(c), []
    for axis, length in zip((1, 2, 0, 3, 0, 3), lengths):
        start = tuple(pos)
        pos[axis] += length
        segments.append((axis, start, tuple(pos)))
    return segments


def lines():
    def parallel(seg, other):
        i, u, w = seg
        j, v, z = other
        return (i == j and all(u[l] == v[l] for l in range(4) if l != i)
                and max(u[i], v[i]) < min(w[i], z[i]))

    for P in (5, 8, 11):
        for h in (128, 179):
            for small in product((0, h), repeat=4):
                for shift in product((0, 1), repeat=4):
                    v = tuple(x+5*P+s for x, s in zip(small, shift))
                    left = runs((0,)*4, v, P)
                    for ds in product((-1, 0, 1), repeat=4):
                        w = add(v, ds)
                        right = runs(small, w, P)
                        check("path displacement", left[-1][2] == v and right[-1][2] == w)
                        if any(ds[:3]):
                            check("time line", not any(parallel(left[5], s) for s in right))
                        elif ds[3]:
                            check("penultimate line", not any(parallel(left[4], s) for s in right))
                        else:
                            check("common short tail", left[4:] == right[4:])
                            diff = [i for i in range(4) if left[i] != right[i]]
                            if diff:
                                k = max(diff)
                                check("last different axis", left[k][2] == right[k][2])
                                if k > 0:
                                    check("moving transverse line", left[k][1][1] == v[1])
                                else:
                                    check("straight axis 2", all(small[i] == 0 for i in (0, 2, 3)))
    # Reciprocity also holds across a periodic cut in each coordinate.
    for x, z in product(range(7), repeat=2):
        for u, v in product(range(-3, 4), repeat=2):
            X, Z = (95+x, 22, 7, 13), (95+z, 22+u, 7, 13+v)
            def witness(site, p):
                return any(all(min((i-j) % 96, (j-i) % 96) <= 1 for i, j in zip(site, end))
                           for segment in p for end in segment[1:])
            test = (witness((X[0] % 96, *X[1:]), runs((91, 18, 0, 8), Z, 3))
                    and witness((Z[0] % 96, *Z[1:]), runs((89, 16, 0, 6), X, 3)))
            if {x, z} == {0, 1} and u == v == 0:
                check("crosses the periodic cut", test and abs(X[0] % 96-Z[0] % 96) == 95)
            check("mutual arrows", test == (max(abs(x-z), abs(u), abs(v)) <= 1))


def minors():
    # Original positive exponent in six Grassmann variables.
    n = 6
    pairs = list(combinations(range(n), 2))
    eye = [tuple(int(i == j) for j in range(n)) for i in range(n)]
    unit = [1 << i for i in range(n)]
    factor = [[(-1)**sum((mask >> i).bit_count() for i in unit_indices)
               for mask in range(1 << n)] for unit_indices in
              ([i+1 for i in range(n) if other & (1 << i)] for other in range(1 << n))]

    def minor(A, rows):
        z = {0: 1}

        def multiply(terms):
            new = Counter()
            for b, y in terms:
                for a, x in z.items():
                    if not a & b and x*y:
                        new[a | b] += x*y*factor[b][a]
            return new

        for x, (i, j) in zip(A, pairs):
            if x:
                z = multiply(((0, 1), (unit[i] | unit[j], x)))
        for row in rows:
            z = multiply(zip(unit, row))
        return z.get((1 << n)-1, 0)

    skew = tuple(int((i, j) in ((0, 1), (2, 3), (4, 5))) for i, j in pairs)
    check("positive exponent", minor(skew, []) == 1)
    check("field order", minor(skew, (eye[3], eye[2])) == -1)
    # Polynomial degree <= (n+r)/2 <= 6. Exact central derivative at 0.
    saw_zero = saw_response = saw_minus = False
    for seed, r in product(range(32), range(0, 7, 2)):
        A = tuple((seed % 3+1)*x if j < 2*(seed % 4) else 0 for x, (_, j) in zip(skew, pairs))
        B = tuple(((seed+3*i+5*j+2*i*j) % 11)-5 for i, j in pairs)
        rows = tuple(eye[(i+seed) % n] for i in range(r))
        slope = tuple(tuple((seed*i+3*j+2+i*j) % 5-2 for j in range(n)) for i in range(r))

        def value(t):
            return minor(add(A, scale(t, B)), tuple(add(u, scale(t, v)) for u, v in zip(rows, slope)))

        direct = sum(k*(value(t)-value(-t)) for t, k in ((1, 45), (2, -9), (3, 1)))
        leg = sum(minor(A, rows[:i]+(slope[i],)+rows[i+1:]) for i in range(r))
        kernel = sum(x*minor(A, (eye[i], eye[j])+rows) for (i, j), x in zip(pairs, B))
        check("minor derivative", direct == 60*(leg+kernel))
        if not minor(A, ()):
            saw_zero |= bool(direct and not value(0))
            saw_response |= bool(kernel and r)
        if kernel:
            saw_minus |= direct != 60*(leg-kernel)
    check("singular nonzero derivative", saw_zero and saw_response)
    check("reversed sign fails", saw_minus)


def coefficients():
    # These are formal independent readings. The two outputs use conjugate rules.
    for k, s, t in product(range(1, 6), range(-6, 7), range(-5, 6)):
        if t == 0 or 2*s == t:
            continue
        r = Q(2*k, 2*s-t)
        for j in range(-4, 5):
            coeffs = [(Q(p+j, 11), Q(p*j+1, 7)) for p in range(5)]
            coeffs += [(Q(s, k)-1-sum(c[0] for c in coeffs), Q(t, k)-sum(c[1] for c in coeffs))]
            terms = [(-r*(x-y/2), -Q(k, t)*y) for x, y in coeffs]
            total = tuple(sum(c) for c in zip(*terms))
            check("trace and traceless coefficients", total == (r-1, -1))
            check("negative variation", add(total, (1, 1)) == (r, 0))
            check("corrected insertion", add(total, (1-r, 1)) == (0, 0))
            check("original term survives", total[1] != 0)
            for residue in range(-2, 3):
                G = (Q(s, k), Q(t, k), Q(7), Q(j), Q(k))
                B = (Q(t), Q(k), Q(s), Q(j), Q(residue))
                e = B[4]/G[4]
                V = add(B, scale(-e, G))
                check("gauge elimination", V[4] == 0 and add(V, scale(e, G)) == B)
                for a, b in ((0, 2), (1, 3)):
                    check("positive derivative", V[a]-V[b] == B[a]-B[b]-e*(G[a]-G[b]))


if __name__ == "__main__":
    for run in (sources, transport, cycles, rotations, lines, minors, coefficients):
        run()
    for name, n in sorted(COUNT.items()):
        print("PASS", name, n)
    print("PASS", sum(COUNT.values()), "checks in", len(COUNT), "groups")
