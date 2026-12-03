"""Exact area, cube-incidence, spin-seam and finite-cutoff checks."""
from fractions import Fraction as Q
from itertools import combinations, product

axes = range(4)


def step(site, axis, offset=1, period=6):
    return tuple((n+offset) % period if i == axis else n for i, n in enumerate(site))


def cube_faces(site, directions):
    for normal in directions:
        plane = tuple(sorted(set(directions)-{normal}))
        yield site, plane
        yield step(site, normal), plane


def check_cube_families():
    for plane in combinations(axes, 2):
        root = (0, 0, 0, 0)
        marked = (root, plane)
        others = set()
        for transverse in set(axes)-set(plane):
            for site in (root, step(root, transverse, -1)):
                faces = set(cube_faces(site, (*plane, transverse))) - {marked}
                assert len(faces) == 5 and others.isdisjoint(faces)
                others.update(faces)
        choices = [{f for f in others | {marked} if i in f[1]} for i in plane]
        assert len(choices[0]) == len(choices[1]) == 13
        assert choices[0] | choices[1] == others | {marked}
    x = Q(29, 30)
    assert 16*x**5-20*x**3+5*x > Q(1, 4)
    assert 1-Q(1,4)+10*(1-x) == Q(13,12)


def check_flux_lift():
    # Unit quaternions as (sign, basis label); the nontrivial seam values
    # are two anticommuting units. Their sign choices do not affect the faces.
    mult = ((1, 2, 3, 4), (2, -1, 4, -3), (3, -4, -1, 2), (4, 3, -2, -1))
    def mul(x, y):
        return (1 if x*y>0 else -1)*mult[abs(x)-1][abs(y)-1]
    def inv(x):
        return x if abs(x)==1 else -x
    n = 6
    def link(x, i):
        return i+1 if i in (1,2) and x[i] == n-1 else 1
    defects = set()
    for x in product(range(n), repeat=4):
        for i,j in combinations(axes,2):
            p = mul(mul(link(x,i), link(step(x,i),j)),
                    inv(mul(link(x,j), link(step(x,j),i))))
            assert abs(p) == 1
            if p == -1:
                defects.add((x,(i,j)))
    assert len(defects) == n*n
    assert all(plane == (1,2) and x[1] == x[2] == n-1 for x,plane in defects)
    for x in product(range(n), repeat=4):
        for directions in combinations(axes,3):
            assert sum(f in defects for f in cube_faces(x,directions)) % 2 == 0


def check_bounds():
    n = 36
    r_upper = Q(16*99, 70*6*n**3)
    assert Q(99,70)**2 > 2
    assert 80**2*r_upper < Q(13,25) < Q(3,4)**2
    assert 6*n**4*(Q(1,79)+Q(3,80))*Q(13,25)**(n*n) < Q(1,2**1200)
    assert Q(2593,2591)**1296 < Q(11,4)
    assert 1296*7776 == 6*n**4
    assert 6**3 < 15**2
    assert 3*2592*Q(11,4)**7776*Q(15,n**3)**(n*n) < Q(1,2**3650)
    assert (16*9)**2*2 < n**3


if __name__ == '__main__':
    check_cube_families()
    check_flux_lift()
    check_bounds()
    print('Six 13-face pairs, periodic flux sheet, trace floor, and all finite-cutoff bounds passed.')
