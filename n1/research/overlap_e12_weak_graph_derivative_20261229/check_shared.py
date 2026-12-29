"""A shared axial interval, a private polygon run, and the free-vertex identity."""
from pathlib import Path
import runpy

g = runpy.run_path(str(Path(__file__).with_name("check_group.py")))
GROUP, ZERO, COLORS = (g[n] for n in ("GROUP", "ZERO", "COLORS"))
mul, bar, gen, check = (g[n] for n in ("mul", "bar", "gen", "check"))
scale, plus, walk, reverse = (g[n] for n in ("scale", "plus", "walk", "reverse"))


def layer(links, variable, dw, flipped):
    p = []
    for key, u in links:
        current = [(u, dw if key == variable else ZERO)]
        p.extend(reverse(current) if key in flipped else current)
    return walk(p)


def cuts():
    n = 0
    # A polygon may use a shared variable twice, in either orientation,
    # on opposite sides of the private run. Keep that run unchanged.
    for index, u in enumerate(GROUP):
        p, q, r, s = (GROUP[(index+i) % 24] for i in (1, 7, 11, 18))
        for c in COLORS:
            for mask in range(8):
                flips = {i for i in range(3) if mask & 1 << i}
                # Axial variable is p u^{+/-1} q. Vary u for the left action on it.
                A = [(4, p), (0, u), (5, q)]
                axis = mul(mul(bar(p), gen(c)), p)
                du = scale(-1, mul(u, axis)) if 0 in flips else mul(axis, u)
                w, dw = layer(A, 0, du, flips)
                check(dw == mul(gen(c), w), c, mask)
                start = end = None
                for private in GROUP[:8]:
                    L = [(6, r), (1, u), (7, private), (2, u), (8, s)]
                    z, d1 = layer(L, 1, du, flips)
                    _, d2 = layer(L, 2, du, flips)
                    left = mul(d1, bar(z))
                    right = mul(bar(z), d2)
                    if start is None:
                        start, end = left, right
                    # The two appropriate velocity components are independent of
                    # the private run. Their sum is the entire polygon hit.
                    check((left, right) == (start, end), c, mask)
                    joint = [(i if i != 2 else 1, v) for i, v in L]
                    full = []
                    for (i, v), (j, _) in zip(joint, L, strict=True):
                        one = [(v, du if i == 1 else ZERO)]
                        full.extend(reverse(one) if j in flips else one)
                    check(walk(full) == (z, plus(mul(left, z), mul(z, right))), c, mask)
                    n += 1
    return n


def vertex():
    total = 0
    # The component about the generating axis has zero infinitesimal change.
    for j in COLORS:
        T = gen(j)
        for v in GROUP:
            delta = plus(mul(T, v), scale(-1, mul(v, T)))
            check(delta[j] == 0, j, v)
            for u in GROUP:
                # Left variation of the outgoing edge and right inverse hit on the incoming one.
                check(walk([(u, scale(-1, mul(u, T))), (v, mul(T, v))]) == (mul(u, v), ZERO))
                total += 1
    return total


if __name__ == "__main__":
    print("PASS", cuts(), "shared-interval derivatives,", vertex(), "free-vertex cancellations")
