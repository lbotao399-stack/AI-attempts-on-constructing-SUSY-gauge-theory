"""Exact off-shell graded checks of the quartic pullback construction.

This is an independent algebra check of the chain rule and the generated
quartic contact. It uses the project's four-dimensional SU(2) continuum
action, all four Euclidean gamma matrices, ordinary commuting gauge waves,
and anticommuting gluino waves and SUSY parameter. The four external wave
amplitudes are polarized (their squares vanish); this extracts a multilinear
coefficient without approximating their momenta. Momentum is never projected
to a finite box. Thus differentiation obeys the exact Leibniz rule.

The nonlinear field map is A -> A + j(chi)/6,
chi -> chi - gamma_mu[A_mu,chi]/4. It is an algebraic control of the general
formula, NOT an identification with Craig's full reconstruction map. Local
and global existence for the actual fixed S2,S3 use the analytic proofs.
"""

from itertools import combinations

from sympy import I, Rational, expand, eye, kronecker_product, symbols
from sympy.physics.matrices import msigma


gamma = tuple(kronecker_product(msigma(2), msigma(j)) for j in (1, 2, 3))
gamma += (kronecker_product(msigma(1), eye(2)),)
charge = gamma[1] * gamma[3]
cgamma = tuple(charge * g for g in gamma)


class Waves:
    def __init__(self, momenta, fermion_legs):
        self.momenta = momenta
        self.odd = sum(1 << j for j in fermion_legs) | 16
        self.products = {}
        for a in range(32):
            for b in range(32):
                if a & b:
                    continue
                inversions = sum(
                    1 for i in range(5) for j in range(i)
                    if a & self.odd & (1 << i) and b & self.odd & (1 << j)
                )
                self.products[a, b] = (a | b, (-1)**inversions)

    @staticmethod
    def add(*terms):
        out = {}
        for scale, polynomial in terms:
            for mask, value in polynomial.items():
                out[mask] = out.get(mask, 0) + scale * value
        return {k: v for k, value in out.items() if (v := expand(value)) != 0}

    def mul(self, a, b):
        out = {}
        for i, x in a.items():
            for j, y in b.items():
                product = self.products.get((i, j))
                if product is not None:
                    mask, sign = product
                    out[mask] = out.get(mask, 0) + sign*x*y
        return {k: v for k, value in out.items() if (v := expand(value)) != 0}

    def derivative(self, a, mu):
        return {
            mask: expand(I * sum(self.momenta[j][mu] for j in range(4)
                                 if mask & (1 << j)) * value)
            for mask, value in a.items()
            if sum(self.momenta[j][mu] for j in range(4) if mask & (1 << j)) != 0
        }

    def bracket(self, a, b):
        return [self.add((1, self.mul(a[(j+1) % 3], b[(j+2) % 3])),
                         (-1, self.mul(a[(j+2) % 3], b[(j+1) % 3])))
                for j in range(3)]

    @staticmethod
    def zero():
        return ([{} for _ in range(12)], [{} for _ in range(12)])

    def fields_add(self, *terms):
        return tuple([self.add(*[(scale, fields[k][j]) for scale, fields in terms])
                      for j in range(12)] for k in range(2))

    def strength(self, fields, nonlinear=True):
        a, _ = fields
        result = {}
        for mu, nu in combinations(range(4), 2):
            comm = self.bracket(a[3*mu:3*mu+3], a[3*nu:3*nu+3])
            result[mu, nu] = [self.add(
                (1, self.derivative(a[3*nu+c], mu)),
                (-1, self.derivative(a[3*mu+c], nu)),
                (int(nonlinear), comm[c])) for c in range(3)]
        return result

    def dirac(self, fields, nonlinear=True, derivative=True):
        a, chi = fields
        out = [{} for _ in range(12)]
        for mu in range(4):
            for beta in range(4):
                comm = self.bracket(a[3*mu:3*mu+3], [chi[4*c+beta] for c in range(3)])
                for c in range(3):
                    value = self.add(
                        (int(derivative), self.derivative(chi[4*c+beta], mu)),
                        (int(nonlinear), comm[c]))
                    for alpha in range(4):
                        out[4*c+alpha] = self.add((1, out[4*c+alpha]),
                                                (gamma[mu][alpha, beta], value))
        return out

    def action(self, fields):
        a, chi = fields
        f = self.strength(fields)
        dchi = self.dirac(fields)
        out = {}
        for values in f.values():
            for value in values:
                out = self.add((1, out), (Rational(1, 2), self.mul(value, value)))
        for c in range(3):
            for alpha in range(4):
                for beta in range(4):
                    if charge[alpha, beta]:
                        out = self.add((1, out), (charge[alpha, beta]/2,
                            self.mul(chi[4*c+alpha], dchi[4*c+beta])))
        return out

    def susy(self, fields, parameter, degree):
        a, chi = fields
        da, dc = self.zero()
        if degree == 1:
            for mu in range(4):
                for c in range(3):
                    da[3*mu+c] = self.add(*[
                        (-cgamma[mu][alpha, parameter], self.mul(chi[4*c+alpha], {16: 1}))
                        for alpha in range(4)])
        f = self.strength(fields, nonlinear=(degree == 2))
        if degree == 2:
            linear = self.strength(fields, nonlinear=False)
            f = {key: [self.add((1, x), (-1, y))
                       for x, y in zip(values, linear[key])] for key, values in f.items()}
        for (mu, nu), values in f.items():
            matrix = -gamma[mu] * gamma[nu]
            for c in range(3):
                for alpha in range(4):
                    dc[4*c+alpha] = self.add((1, dc[4*c+alpha]),
                        (matrix[alpha, parameter], self.mul(values[c], {16: 1})))
        return da, dc

    def quadratic_map(self, fields):
        _, chi = fields
        da, dc = self.zero()
        for mu in range(4):
            for c in range(3):
                for b, d, sign in (((c+2) % 3, (c+1) % 3, 1),
                                   ((c+1) % 3, (c+2) % 3, -1)):
                    for alpha in range(4):
                        for beta in range(4):
                            da[3*mu+c] = self.add((1, da[3*mu+c]),
                                (sign*cgamma[mu][alpha, beta]/12,
                                 self.mul(chi[4*b+alpha], chi[4*d+beta])))
        dc = [self.add((-Rational(1, 4), x))
              for x in self.dirac(fields, nonlinear=True, derivative=False)]
        return da, dc

    def differential(self, quadratic_function, fields, tangent):
        return self.fields_add(
            (1, quadratic_function(self.fields_add((1, fields), (1, tangent)))),
            (-1, quadratic_function(fields)), (-1, quadratic_function(tangent)))

    def completed_action(self, fields):
        return self.action(self.fields_add((1, fields), (1, self.quadratic_map(fields))))


def polarizations(waves, fermion_legs, choice):
    a, chi = waves.zero()
    for leg in range(4):
        if leg in fermion_legs:
            for c in range(3):
                for spin in range(4):
                    value = ((leg+2)*(spin+1)+(choice+1)*c) % 5-2
                    if value:
                        chi[4*c+spin][1 << leg] = value
        else:
            for mu in range(4):
                for c in range(3):
                    value = ((leg+1)*(mu+2)+(choice+2)*(c+1)) % 7-3
                    if value:
                        a[3*mu+c][1 << leg] = value
    return a, chi


def verify(symbolic=False):
    if symbolic:
        independent = [symbols(f"p{j}_0:4") for j in range(3)]
    else:
        independent = [(1, 2, -1, 3), (-2, 1, 4, -1), (3, -1, 2, 2)]
    momenta = independent + [tuple(-sum(p[mu] for p in independent) for mu in range(4))]
    counts = {"ward": 0, "missing_cubic_variation": 0, "missing_quartic_contact": 0}
    for fermion_legs in ((3,), (1, 2, 3)):
        waves = Waves(momenta, fermion_legs)
        for choice in range(1 if symbolic else 2):
            fields = polarizations(waves, fermion_legs, choice)
            mapped = waves.quadratic_map(fields)
            original_action = waves.action(fields)
            complete_action = waves.completed_action(fields)
            for parameter in range(4):
                q0 = waves.susy(fields, parameter, 1)
                q1 = waves.fields_add(
                    (1, waves.susy(mapped, parameter, 1)),
                    (1, waves.susy(fields, parameter, 2)),
                    (-1, waves.differential(waves.quadratic_map, fields, q0)))
                q2 = waves.fields_add(
                    (1, waves.differential(lambda x: waves.susy(x, parameter, 2), fields, mapped)),
                    (-1, waves.differential(waves.quadratic_map, fields, q1)))
                full = waves.fields_add((1, q0), (1, q1), (1, q2))
                variation = waves.add(
                    (1, waves.completed_action(waves.fields_add((1, fields), (1, full)))),
                    (-1, complete_action))
                coefficient = expand(variation.get(31, 0))
                assert coefficient == 0, (fermion_legs, choice, parameter, coefficient)
                counts["ward"] += 1
                incomplete = waves.fields_add((1, q0), (1, q1))
                missing_q2 = waves.completed_action(waves.fields_add((1, fields), (1, incomplete)))
                counts["missing_cubic_variation"] += expand(missing_q2.get(31, 0)) != 0
                # Removing the generated quartic changes only delta_0 S_4.
                shifted = waves.fields_add((1, fields), (1, q0))
                contact_variation = waves.add(
                    (1, waves.completed_action(shifted)), (-1, waves.action(shifted)),
                    (-1, complete_action), (1, original_action))
                counts["missing_quartic_contact"] += expand(contact_variation.get(31, 0)) != 0
    assert counts["missing_cubic_variation"] > 0
    assert counts["missing_quartic_contact"] > 0
    print("Four-dimensional SU(2) quartic pullback, both A^3 chi and A chi^3 channels:", counts)
    print("Exact commuting/Grassmann signs, all four SUSY components, and both omission controls passed.")


if __name__ == "__main__":
    verify()
