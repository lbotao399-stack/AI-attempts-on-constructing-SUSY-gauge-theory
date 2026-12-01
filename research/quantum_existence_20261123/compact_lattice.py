"""Finite periodic SU(2) spatial lattice for the compact Hamiltonian proof.

Quaternion arithmetic uses exact fractions. W, its left-invariant link
gradient, and its second derivative along any product geodesic are provided.
No sampling, finite differences, or claim about a four-dimensional continuum
limit enters this module. The supersymmetric Hamiltonian on forms is specified
by Q=exp(-W) d exp(W) and H=(Q Q*+Q* Q)/2 in the companion proof.
"""

from fractions import Fraction as F
from itertools import product, combinations


ONE = (F(1), F(0), F(0), F(0))
ZERO = (F(0),) * 4


def add(a, b):
    return tuple(x + y for x, y in zip(a, b))


def scale(a, b):
    return tuple(b * x for x in a)


def conjugate(a):
    return (a[0], -a[1], -a[2], -a[3])


def multiply(a, b):
    return (
        a[0]*b[0]-a[1]*b[1]-a[2]*b[2]-a[3]*b[3],
        a[0]*b[1]+a[1]*b[0]+a[2]*b[3]-a[3]*b[2],
        a[0]*b[2]-a[1]*b[3]+a[2]*b[0]+a[3]*b[1],
        a[0]*b[3]+a[1]*b[2]-a[2]*b[1]+a[3]*b[0],
    )


def ordered_product(factors):
    result = ONE
    for factor in factors:
        result = multiply(result, factor)
    return result


def generator(a):
    return tuple(F(1, 2) if j == a + 1 else F(0) for j in range(4))


class CubicLattice:
    def __init__(self, side):
        if side < 4:
            raise ValueError("The proof uses side >= 4 to avoid identified plaquette edges.")
        self.side = side
        self.sites = tuple(product(range(side), repeat=3))
        self.edges = tuple((site, direction) for site in self.sites for direction in range(3))
        self.index = {edge: j for j, edge in enumerate(self.edges)}
        self.plaquettes = []
        for site in self.sites:
            for a, b in combinations(range(3), 2):
                self.plaquettes.append(((self.index[(site, a)], 1),
                                        (self.index[(self.shift(site, a), b)], 1),
                                        (self.index[(self.shift(site, b), a)], -1),
                                        (self.index[(site, b)], -1)))

    def shift(self, site, direction):
        return tuple((x + (j == direction)) % self.side for j, x in enumerate(site))

    def factors(self, links, plaquette):
        return tuple(links[edge] if orientation == 1 else conjugate(links[edge])
                     for edge, orientation in plaquette)

    def superpotential(self, links, kappa):
        return kappa * sum((1 - ordered_product(self.factors(links, p))[0] for p in self.plaquettes), F(0)) / 2

    def gauge_transform(self, links, gauge):
        return tuple(multiply(multiply(gauge[site], links[j]), conjugate(gauge[self.shift(site, direction)]))
                     for j, (site, direction) in enumerate(self.edges))

    def gradient(self, links, kappa):
        result = [[F(0) for _ in range(3)] for _ in self.edges]
        for plaquette in self.plaquettes:
            factors = self.factors(links, plaquette)
            for slot, (edge, orientation) in enumerate(plaquette):
                for a in range(3):
                    derivative = multiply(factors[slot], generator(a)) if orientation == 1 else scale(multiply(generator(a), factors[slot]), -1)
                    replaced = list(factors)
                    replaced[slot] = derivative
                    result[edge][a] -= kappa * ordered_product(replaced)[0] / 2
        return tuple(tuple(row) for row in result)

    def geodesic_second_derivative(self, links, velocities, kappa):
        result = F(0)
        for plaquette in self.plaquettes:
            factors = self.factors(links, plaquette)
            first, second = [], []
            for slot, (edge, orientation) in enumerate(plaquette):
                algebra = (F(0),) + tuple(x / 2 for x in velocities[edge])
                first.append(multiply(factors[slot], algebra) if orientation == 1 else scale(multiply(algebra, factors[slot]), -1))
                second.append(scale(factors[slot], -sum(x*x for x in velocities[edge]) / 4))
            coefficient = F(0)
            for slot in range(4):
                replaced = list(factors)
                replaced[slot] = second[slot]
                coefficient += ordered_product(replaced)[0]
            for a, b in combinations(range(4), 2):
                replaced = list(factors)
                replaced[a], replaced[b] = first[a], first[b]
                coefficient += 2 * ordered_product(replaced)[0]
            result -= kappa * coefficient / 2
        return result


def main():
    lattice = CubicLattice(4)
    kappa = F(1, 16)
    controls = tuple(tuple(F(x) for x in q) for q in (
        ONE, (F(3, 5), F(4, 5), 0, 0), (F(5, 13), 0, F(12, 13), 0),
        (F(7, 25), 0, 0, F(24, 25)), (F(1, 2),) * 4, (-F(3, 5), 0, F(4, 5), 0)))
    for link in controls:
        assert multiply(link, conjugate(link)) == ONE
    links = tuple(controls[(11 * j + j // 7) % len(controls)] for j in range(len(lattice.edges)))
    gauge = {site: controls[(site[0] + 2 * site[1] + 3 * site[2]) % len(controls)] for site in lattice.sites}
    transformed = lattice.gauge_transform(links, gauge)
    value = lattice.superpotential(links, kappa)
    assert 0 < value < kappa * len(lattice.plaquettes)
    assert lattice.superpotential(transformed, kappa) == value
    gradient = lattice.gradient(links, kappa)
    transformed_gradient = lattice.gradient(transformed, kappa)
    for edge, (site, direction) in enumerate(lattice.edges):
        endpoint = gauge[lattice.shift(site, direction)]
        tangent = (F(0),) + gradient[edge]
        rotated = multiply(multiply(endpoint, tangent), conjugate(endpoint))
        assert transformed_gradient[edge] == rotated[1:]
    assert sum(x*x for row in gradient for x in row) == sum(x*x for row in transformed_gradient for x in row)
    print("Periodic spatial lattice: sites=64, links=192, plaquettes=192.")
    print("Noncommuting rational SU(2) configuration: exact W =", value)
    print("All 576 force components transform by the endpoint adjoint action; W and |grad W|^2 invariant.")

    velocities = tuple(tuple(F(((edge // 3) * (a + 1) + edge + 2 * a) % 5 - 2) for a in range(3)) for edge in range(len(lattice.edges)))
    second = lattice.geodesic_second_derivative(links, velocities, kappa)
    bound = 2 * kappa * sum(x*x for row in velocities for x in row)
    assert abs(second) <= bound
    print("Product-geodesic Hessian: exact second derivative =", second)
    print("Verified |Hess W(v,v)| <= 2*kappa*||v||^2 =", bound)

    # Independent trace expansion at the identity: W''=kappa/8 ||curl velocity||^2.
    identity_links = (ONE,) * len(lattice.edges)
    curl_squared = sum(sum(sum(orientation * velocities[edge][a] for edge, orientation in plaquette)**2
                          for a in range(3)) for plaquette in lattice.plaquettes)
    identity_second = lattice.geodesic_second_derivative(identity_links, velocities, kappa)
    assert identity_second == kappa * curl_squared / 8
    assert identity_second > 0
    assert lattice.gradient(identity_links, kappa) == ((F(0),) * 3,) * len(lattice.edges)
    print("Identity Hessian: W''=kappa*||curl v||^2/8 =", identity_second)
    print("Exact lattice geometry, gauge covariance, Hessian and quadratic coefficient checks passed.")


if __name__ == "__main__":
    main()
