"""Exact cubical ranks, weighted face counts and Ward-bound constants."""
from fractions import Fraction as Q
from itertools import combinations, product
from math import factorial

axes = range(4)


def shift(site, axis, period=3):
    return tuple((v+1) % period if j == axis else v for j, v in enumerate(site))


def rank_mod_two(rows):
    pivots = {}
    for row in rows:
        while row:
            leading = row.bit_length()-1
            if leading not in pivots:
                pivots[leading] = row
                break
            row ^= pivots[leading]
    return len(pivots)


def check_lifts():
    sites = tuple(product(range(3), repeat=4))
    site_id = {x: i for i, x in enumerate(sites)}
    edges = {(x, i): 4*site_id[x]+i for x in sites for i in axes}
    endpoints = [(1 << site_id[x]) ^ (1 << site_id[shift(x,i)]) for x,i in edges]
    faces = []
    for x in sites:
        for i,j in combinations(axes,2):
            face_edges = ((x,i), (shift(x,i),j), (shift(x,j),i), (x,j))
            faces.append(sum(1 << edges[e] for e in face_edges))
    d0 = rank_mod_two(endpoints)
    d1 = rank_mod_two(faces)
    assert d0 == len(sites)-1 and d1 == 3*(len(sites)-1)
    assert len(edges)-d1-d0 == 4
    return d0, d1


def check_ghost_cost():
    slope = Q(1,6)
    assert Q(3,1)**2/8 < Q(17,16)**2
    conjugates = Q(17,32)*(slope**2 + 2*(2*slope)**2)
    assert conjugates == Q(17,128)
    angle = Q(25,16)
    cos_lower = sum((-1)**k*angle**(2*k)/factorial(2*k) for k in range(4))
    assert cos_lower > Q(1,256)
    per_cube = slope*angle-conjugates
    cost = Q(255,256) + 4*per_cube
    assert (per_cube,cost) == (Q(49,384),Q(1157,768))
    assert (6-4*cost, 4-4*cost, 5-4*cost) == (
        Q(-5,192), Q(-389,192), Q(-197,192))
    assert 512*30*Q(1,4)**2 == 960
    for plane in combinations(axes,2):
        for normal in set(axes)-set(plane):
            lateral = [tuple(sorted((side,normal))) for side in plane for _ in range(2)]
            other = [plane,*lateral]
            counts = [sum(axis in f for f in other) for axis in plane]
            assert counts == [3,3]
            assert [sum(axis in f for axis in plane) for f in other] == [2,1,1,1,1]


if __name__ == '__main__':
    print('Binary site/face coboundary ranks on the period-three four-torus:', check_lifts())
    check_ghost_cost()
    print('Four independent center periods and all three cutoff Ward exponents passed.')
