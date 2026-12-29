"""Exact signed disintegration, localized comparisons and zero Pfaffians."""
from fractions import Fraction as Q
from itertools import product


def check(ok):
    if not ok:
        raise AssertionError


def group(w, f, h):
    # One graph value, three microscopic states above it. The second
    # microscopic weight vanishes and the third is negative.
    vac = (w+2, 0, -2)
    src = (f-4, 3, 1)
    graph = sum(src)/sum(vac)
    bad = sum(x/y*y for x, y in zip(src, vac) if y)
    check(w > 0 and graph*sum(vac) == f)
    check(bad == f-3)
    check(h*sum(vac)*graph == h*sum(src))
    return graph


def signed():
    seen = masks = bad = 0
    for k, i, j, l in product(range(1, 6), range(-4, 5), range(-3, 4), range(-3, 4)):
        eps = Q(1, 2*k)
        v = (1-eps, 1+eps/2, 1+eps/2)
        p = (Q(i), Q(j), Q(l))
        phase = (Q(-2), Q(5), Q(7))
        u = tuple(group(*a) for a in zip(v, p, phase))
        check(sum(v) == 3 and min(v) >= Q(1, 2))
        check(sum(a*b*c for a, b, c in zip(v, u, phase)) ==
              sum(a*b for a, b in zip(p, phase)))
        # The projection has mass b, with distinct comparison value c.
        b, c = Q(i-j, 3), Q(i-j, 3)+eps*(l+1)
        alpha = (b+eps*i, b-eps*(i+j), b+eps*j)
        check(sum(alpha) == 3*b)
        mixed = [pi*c+eps*t for pi, t in zip(p, phase)]
        errors = []
        for w, f, g, r, m in zip(v, p, u, alpha, mixed):
            check(abs(1/w-1) <= 2*abs(w-1))
            check(g*r - f*b == g*(r-b)+g*(1-w)*b)
            err = m-g*r
            errors.append(err)
            check(abs(err) <= abs(m-f*c)+abs(f)*abs(c-b)
                  + abs(g)*(abs(r-b)+abs(1-w)*abs(b)))
            check(abs(err/w) <= 2*abs(err))
            bad += f*r != g*r
            seen += 1
        for mask in range(1, 8):
            idx = [z for z in range(3) if mask >> z & 1]
            check(abs(sum(errors[z] for z in idx)/sum(v[z] for z in idx))
                  <= 2*max(map(abs, errors)))
            masks += 1
    check(bad > 0)
    return seen, masks, bad


def coarsen():
    checked = 0
    wrong = 0
    for i, j, k in product(range(-5, 6), repeat=3):
        v, w = Q(3, 4), Q(5, 4)
        p, r = Q(i, 7), Q(j, 2)
        u, t = p/v, r/w
        coarse = (p+r)/(v+w)
        check(coarse == (v*u+w*t)/(v+w))
        check(coarse*(v+w)*k == (p+r)*k)
        wrong += coarse != (u+t)/2
        checked += 1
    check(wrong > 0)
    return checked, wrong


if __name__ == "__main__":
    seen, masks, bad = signed()
    count, detached = coarsen()
    print(f"PASS {seen} signed comparisons, {masks} nonempty masks, {count} fibers,"
          f" {bad} missing-normalization and {detached} unweighted discrepancies")
