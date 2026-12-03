"""Exact graph identities for the connected superlevel and signed thermal seam."""

from fractions import Fraction
from itertools import product
from math import prod


def torus(n):
    sites = list(product(range(n), repeat=4))
    edges = []
    for x in sites:
        for axis in range(4):
            y = list(x)
            y[axis] = (y[axis]+1) % n
            seam = -1 if axis == 0 and y[axis] == 0 else 1
            edges.append((x, tuple(y), seam))
    return sites, edges


def components(region, edges):
    adjacency = {x: [] for x in region}
    for x, y, _ in edges:
        if x in region and y in region:
            adjacency[x].append(y)
            adjacency[y].append(x)
    unseen = set(region)
    while unseen:
        stack = [unseen.pop()]
        component = set(stack)
        while stack:
            for y in adjacency[stack.pop()]:
                if y in unseen:
                    unseen.remove(y)
                    stack.append(y)
                    component.add(y)
        yield component


def check_coarea(n, seed):
    sites, edges = torus(n)
    def value(x):
        return ((sum(j*v for j, v in enumerate(x, 1))+seed) % 7) - 3
    field = {x: value(x) for x in sites}
    norm = sum(z*z for z in field.values())
    def direction_error(x, y, seam):
        a, b = field[x], field[y]
        if not a or not b:
            return 0
        return (a//abs(a)-seam*(b//abs(b)))**2

    energy = sum((field[x]-seam*field[y])**2 for x, y, seam in edges)
    radial = sum((abs(field[x])-abs(field[y]))**2 for x, y, _ in edges)
    weighted = sum(abs(field[x]*field[y])*direction_error(x, y, s) for x, y, s in edges)
    assert radial+weighted == energy
    volume = boundary = angular = count = 0
    levels = sorted({0} | {z*z for z in field.values()})
    for lower, upper in zip(levels, levels[1:]):
        region = {x for x in sites if field[x]**2 >= upper}
        for component in components(region, edges):
            k = len(component)
            projections = [len({x[:i]+x[i+1:] for x in component}) for i in range(4)]
            assert prod(projections) >= k**3
            cut = sum((x in component) != (y in component) for x, y, _ in edges)
            assert cut >= 2*(sum(projections)-4*Fraction(k, n))
            internal = [(x, y, s) for x, y, s in edges if x in component and y in component]
            assert 2*len(internal) == 8*k-cut
            volume += (upper-lower)*k
            boundary += (upper-lower)*cut
            angular += (upper-lower)*sum(direction_error(*e) for e in internal)
            count += 1
    assert volume == norm
    assert boundary == sum(abs(field[x]**2-field[y]**2) for x, y, _ in edges)
    assert boundary**2 <= 16*norm*energy
    assert angular == sum(min(field[x]**2,field[y]**2)*direction_error(x,y,s)
                          for x, y, s in edges)
    assert angular <= energy
    return count


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    checked = sum(check_coarea(n, seed) for n in (3, 4, 5) for seed in range(7))
    print(f"{checked} connected periodic superlevel components passed the exact "
          "coarea, boundary, projection, and signed-seam energy identities.")
