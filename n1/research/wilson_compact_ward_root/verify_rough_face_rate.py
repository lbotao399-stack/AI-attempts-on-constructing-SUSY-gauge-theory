"""Finite exact checks for paired sheets, quaternion transport, and transfer cuts."""
from itertools import combinations, product
from sympy import Matrix, Rational, eye, trace


def sheets(n):
    # Choose alternating positions along axis zero. Every outgoing axis-one
    # bond there changes, independently of the other two coordinates.
    selected = {(x, y) for x in range(0, 2 * (n // 2), 2)
                for y in range(n) if (x + y) % 3 != 0}
    target = transverse = 0
    for site in product(range(n), repeat=4):
        for i, j in combinations(range(4), 2):
            if 1 not in (i, j):
                continue
            axis = j if i == 1 else i
            neighbor = list(site)
            neighbor[axis] = (neighbor[axis] + 1) % n
            incident = int(site[:2] in selected) + int(tuple(neighbor[:2]) in selected)
            if axis == 0:
                assert incident <= 1
                target += incident
            else:
                assert incident in (0, 2)
                transverse += incident == 2
    assert target == transverse == 2 * len(selected) * n**2


def multiply(u, v):
    a, b, c, d = u
    e, f, g, h = v
    return (a*e-b*f-c*g-d*h, a*f+b*e+c*h-d*g,
            a*g-b*h+c*e+d*f, a*h+b*g-c*f+d*e)


def adjoint(u):
    return (u[0], -u[1], -u[2], -u[3])


def check_plaquette():
    r, s = Rational(3, 5), Rational(4, 5)
    u, v, w, z = (r,s,0,0), (r,0,s,0), (r,0,0,s), (0,1,0,0)
    plaquette = multiply(multiply(u,v), multiply(adjoint(w),adjoint(z)))
    h = multiply(v,u)
    # z transports between source sites. Transporting h coherently leaves
    # the transverse plaquette half-trace invariant, even for curved links.
    other = multiply(adjoint(z), multiply(h,z))
    new = multiply(multiply(multiply(h,u),v),
                   multiply(adjoint(multiply(other,w)),adjoint(z)))
    assert new == multiply(h, multiply(plaquette,adjoint(h)))
    assert new[0] == plaquette[0]


def thermal_projection():
    transfer = Matrix([[4,1],[1,2]])
    projection = Matrix([[1,0],[0,0]])
    assert transfer * projection != projection * transfer
    for n in (3,4,6,9):
        vacuum = trace(transfer**n)
        one = trace(projection * transfer**n)
        repeated = trace((projection * transfer)**n)
        assert one**n <= repeated * vacuum**(n-1)
        assert 0 <= repeated <= one
        retained = trace(((eye(2)-projection) * transfer)**n)
        assert 0 <= vacuum-retained <= n*one


if __name__ == '__main__':
    for period in (5,6):
        sheets(period)
    check_plaquette()
    thermal_projection()
    print('Odd/even sheet incidence, noncommuting face transport and thermal projections passed.')
