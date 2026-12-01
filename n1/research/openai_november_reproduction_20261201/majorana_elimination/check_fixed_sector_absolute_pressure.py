"""Open-box reflection joins and continuous redistribution of a fixed thermal flux."""
from fractions import Fraction as Q
from functools import cache
from itertools import combinations, product
from pathlib import Path
from runpy import run_path


quat = run_path(str(Path(__file__).with_name("check_spatial_clover_edges.py")))
unit = (1, 0, 0, 0)


def reflected_seams(side):
    n = 2*side

    def next_site(x, axis):
        return tuple((v+int(i == axis)) % n for i, v in enumerate(x))

    def chart(x):
        return tuple(v if v < side else n-1-v for v in x)

    choices = [unit, (0, 1, 0, 0), (0, 0, 1, 0), (Q(1, 2),)*4]

    @cache
    def link(x, axis):
        start, end = chart(x), chart(next_site(x, axis))
        if start == end:
            return unit
        key = min(start, end)
        seed = axis + sum((v+1)**(i+1) for i, v in enumerate(key))
        value = choices[seed % len(choices)]
        return value if end[axis] > start[axis] else quat["inverse"](value)

    joins = 0
    for x in product(range(n), repeat=4):
        for i, j in combinations(range(4), 2):
            xi, xj = next_site(x, i), next_site(x, j)
            if chart(xi) != chart(x) and chart(xj) != chart(x):
                continue
            values = (link(x, i), link(xi, j), quat["inverse"](link(xj, i)), quat["inverse"](link(x, j)))
            result = unit
            for value in values:
                result = quat["multiply"](result, value)
            assert result == unit
            joins += 1
    return joins


def redistributed_flux():
    count = 0
    for n, width, t, flux in product((9, 12, 36), (2, 3), (Q(0), Q(2, 7), Q(1)), (-3, -2, 1, 4)):
        u = [(1-t)/n + t*int(x >= n-width)/width for x in range(n)]
        cum = [sum(u[:x]) for x in range(n)]
        assert sum(u) == 1
        for x, y in product(range(n), repeat=2):
            phase_y = lambda i, j: flux*cum[i]*u[j]
            phase_x = lambda i, j: -flux*int(i == n-1)*cum[j]
            angle = phase_x(x, y) + phase_y((x+1) % n, y) - phase_x(x, (y+1) % n) - phase_y(x, y)
            assert angle == flux*(u[x]*u[y] - int(x == y == n-1))
            assert abs(flux*u[x]*u[y]) <= Q(abs(flux), width**2)
            if t == 1 and x < n-width and y < n-width:
                assert phase_y(x, y) == phase_x(x, y) == 0
            count += 1
    return count


def tree_faces(side):
    loops = 0
    for site in product(range(side), repeat=4):
        for axis in range(4):
            if site[axis] == side-1:
                continue
            faces = []
            for j in range(axis+1, 4):
                for s in range(site[j]):
                    base = tuple(site[k] if k < j else s if k == j else 0 for k in range(4))
                    faces.append((base, axis, j))
            assert len(faces) == len(set(faces)) == sum(site[axis+1:])
            assert len(faces) <= 3*(side-1)
            loops += 1
    return loops


if __name__ == "__main__":
    print(f"{sum(reflected_seams(b) for b in (2,3))} noncommuting reflected joins")
    print(f"{redistributed_flux()} exact flux phases and strip bounds at three periods")
    print(f"{sum(tree_faces(b) for b in (2,3,4,5))} distinct-strip loop checks")
