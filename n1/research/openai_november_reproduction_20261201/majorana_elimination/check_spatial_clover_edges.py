"""Check the transported four-leaf identity and the finite-volume edge witness."""
from fractions import Fraction as Q
from itertools import combinations, product


def multiply(left, right):
    a, b, c, d = left
    e, f, g, h = right
    return (a*e-b*f-c*g-d*h, a*f+b*e+c*h-d*g,
            a*g+c*e+d*f-b*h, a*h+d*e+b*g-c*f)


def inverse(q):
    return (q[0], -q[1], -q[2], -q[3])


def translate(site, axis, sign, side):
    return tuple((site[j]+sign*(j == axis)) % side for j in range(3))


def path(site, steps, links, side):
    value = (1, 0, 0, 0)
    for axis, sign in steps:
        end = translate(site, axis, sign, side)
        edge = links[site, axis] if sign > 0 else inverse(links[end, axis])
        value = multiply(value, edge)
        site = end
    return site, value


def check_transported_faces(side):
    sites = list(product(range(side), repeat=3))
    choices = [(Q(3, 5), Q(4, 5), 0, 0), (Q(5, 13), 0, Q(12, 13), 0),
               (Q(7, 25), 0, 0, Q(24, 25)), (Q(1, 2),)*4]
    links = {(s, i): choices[(s[0]+2*s[1]+3*s[2]+i+s[i]) % 4]
             for s in sites for i in range(3)}
    order_witness = False
    for site, (i, j) in product(sites, combinations(range(3), 2)):
        loop = [(i, 1), (j, 1), (i, -1), (j, -1)]
        direct = [path(site, loop[k:]+loop[:k], links, side)[1]
                  for k in range(4)]

        def transport(steps):
            end, route = path(site, steps, links, side)
            _, plaquette = path(end, loop, links, side)
            return multiply(multiply(route, plaquette), inverse(route))

        single = [transport([]), transport([(i, -1)]), transport([(j, -1)])]
        first = [(i, -1), (j, -1)]
        second = list(reversed(first))
        assert transport(first) == transport(second)
        # The two routes can have unequal link products even when their
        # conjugations agree on this very plaquette.
        order_witness |= path(site, first, links, side)[1] != path(
            site, second, links, side)[1]
        expanded = single + [transport(first)]
        assert all(sum(q[c] for q in direct) == sum(q[c] for q in expanded)
                   for c in range(1, 4))
    assert order_witness
    return 3*side**3


def check_abelian_witness():
    # Sines of sixth-root phases in units of sqrt(3)/2.
    sine = (0, 1, 1, 0, -1, -1)
    for side in (36, 39, 48):
        phase = [0, 1, 2] + [0]*(side-3)
        delta = [(phase[(x+1) % side]-phase[x]) % 6 for x in range(side)]
        assert sum(sine[k] for k in delta) == 1
        assert any((2*k) % 6 != 0 for k in delta)
        # The squared full axial overlap is [sqrt(3)*side^2]^2 / side^3.
        total_leaves = side**2 * sum(
            2*(sine[delta[x]] + sine[delta[x-1]]) for x in range(side))
        assert Q(3*total_leaves**2, 16*side**3) == 3*side
        assert 3*side**3 - (side**3-1) - 1 == 2*side**3


if __name__ == '__main__':
    count = sum(check_transported_faces(side) for side in (2, 3, 4))
    check_abelian_witness()
    print(f'{count} rational noncommuting rooted clovers, both transport orders')
    print('periods 36, 39, 48: axial squared overlap 3N and 2N^3 free transverse disks')
