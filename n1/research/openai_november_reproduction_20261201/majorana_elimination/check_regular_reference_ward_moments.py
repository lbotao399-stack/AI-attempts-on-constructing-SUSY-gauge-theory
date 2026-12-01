"""Exact center-lift Wilson weights, source cofactors and orbit-mean bounds."""
from fractions import Fraction as Q
from functools import cache
from itertools import product
from math import prod
from pathlib import Path
from runpy import run_path

import sympy as sp


HERE = Path(__file__).resolve().parent
algebra = run_path(str(HERE / "check_sparse_wilson_majorana_endpoint.py"))
quaternions = run_path(str(HERE / "check_spatial_clover_edges.py"))


def check_cofactor():
    count = 0
    for value in (-2, 0, 1):
        h, omega, charge, _ = algebra["fixture"](value)
        insert = sp.eye(8)[:, :4] / 2
        g = h + sp.I * insert * insert.T
        ref = omega * g
        ref_inv = ref.inv()
        b = sp.I * omega[:4, :4]
        k = (-b.inv() + insert.T * ref_inv * insert).applyfunc(sp.cancel)
        u = (sp.eye(4) - 2 * sp.I * insert.T * g.inv() * insert).applyfunc(sp.cancel)
        assert (k + (sp.eye(4)+u)*b.inv()/2).applyfunc(sp.cancel).is_zero_matrix
        assert (u.H*u-sp.eye(4)).applyfunc(sp.cancel).is_zero_matrix
        pf = algebra["pfaffian"]
        p, pstar = pf(omega*h)/pf(charge), pf(ref)/pf(charge)
        assert sp.Abs(p) <= sp.Abs(pstar)
        # The polynomial skew comatrix extends Pf(K) K^-1 to singular K.
        cofactor = sp.zeros(4)
        for i in range(4):
            for j in range(i+1, 4):
                rest = [a for a in range(4) if a not in (i, j)]
                cofactor[i, j] = (-1)**(i+j) * pf(k[rest, rest])
                cofactor[j, i] = -cofactor[i, j]
        assert (k*cofactor-pf(k)*sp.eye(4)).applyfunc(sp.cancel).is_zero_matrix
        for i in range(8):
            for j in range(i+1, 8):
                rows = sp.eye(8)[[i, j], :]
                coupling = insert.T * ref_inv * rows.T
                coefficient = p*(rows*ref_inv*rows.T)[0, 1]
                coefficient += pstar*(coupling.T*cofactor*coupling)[0, 1]/pf(-b.inv())
                expected = algebra["source_blade"](omega*h, rows)/pf(charge)
                assert sp.cancel(coefficient-expected) == 0
                count += 1
    return count


SIDE = 36
origin = (0, 0, 0, 0)


def step(site, axis, sign):
    return tuple((x + sign*(i == axis)) % SIDE for i, x in enumerate(site))


@cache
def link(edge):
    site, axis = edge
    units = [(Q(1), Q(0), Q(0), Q(0)), (Q(0), Q(1), Q(0), Q(0)),
             (Q(0), Q(0), Q(1), Q(0)), (Q(0), Q(0), Q(0), Q(1))]
    units += [tuple(Q(v, 2) for v in signs) for signs in product((-1, 1), repeat=4)]
    key = sum((j+2)*(x+1)**2 for j, x in enumerate(site)) + (axis+1)*(3+sum(site))
    return units[key % len(units)]


@cache
def face(base, a, b, offset=0):
    loop = [(a, 1), (b, 1), (a, -1), (b, -1)]
    q, edges, site = (1, 0, 0, 0), [], base
    for axis, sign in loop[offset:]+loop[:offset]:
        end = step(site, axis, sign)
        edge = (site if sign == 1 else end, axis)
        edges.append(edge)
        val = link(edge)
        q = quaternions["multiply"](q, val if sign == 1 else quaternions["inverse"](val))
        site = end
    assert site == base
    return q, frozenset(edges)


def check_center():
    # Two private temporal bonds on each of the actual source/sink slices.
    root_t = (12, 0, 0, 0)
    varied = [(x, 0) for root in (origin, root_t) for x in (root, step(root, 0, -1))]
    incident = {}
    for edge in varied:
        site, axis = edge
        for b in (1, 2, 3):
            for base in (site, step(site, b, -1)):
                val, boundary = face(base, axis, b)
                assert len(set(varied) & boundary) == 1 and boundary not in incident
                incident[boundary] = val[0]

    def wilson(exponent):
        power = 4*exponent
        assert power == int(power)
        return Q(SIDE)**int(power)

    means = {}
    for edge in varied:
        price = sum(q for boundary, q in incident.items() if edge in boundary)
        plus, minus = wilson(price), wilson(-price)
        means[edge] = (plus-minus)/(plus+minus)
    assert len(set(means.values())) > 1
    # Include complete electric and magnetic orientations on both native endpoints.
    leaves = [[face(root, a, b, j) for a, b in ((0, 1), (1, 3)) for j in range(4)]
              for root in (origin, root_t)]
    numerators = [Q(0)]*64
    denominator = Q(0)
    for signs in product((-1, 1), repeat=4):
        eps = dict(zip(varied, signs))
        def parity(boundary):
            return prod(eps.get(edge, 1) for edge in boundary)
        weight = wilson(sum(q*parity(boundary) for boundary, q in incident.items()))
        denominator += weight
        for index, ((_, left), (_, right)) in enumerate(product(*leaves)):
            numerators[index] += weight*parity(left)*parity(right)
    for n, ((_, left), (_, right)) in zip(numerators, product(*leaves)):
        assert n/denominator == prod(means[e] for e in (left ^ right) if e in means)
    assert any(n != denominator and n != 0 for n in numerators)
    return len(numerators)


def check_origin_average():
    count = 0
    for n in (36, 45):
        # Finite exponentially weighted kernel for the time-distance estimate.
        counts = [((19*s+5)**2 % 17) if s % 5 == 0 else 0 for s in range(n)]
        kernel = [Q(1, 2**min(k, n-k)) for k in range(n)]
        squared = [sum(counts[s]*kernel[(h-s) % n] for s in range(n)) / n**3 for h in range(n)]
        assert sum(squared)/n == sum(kernel)*sum(counts)/n**4
        for lag in (n//3-1, n//3, n//3+1):
            # AM-GM on the leakage product at each pair of times followed by summing.
            assert sum((squared[h]+squared[(h+lag) % n])/2 for h in range(n)) == sum(squared)
            count += n
    return count


if __name__ == "__main__":
    print(f"{check_cofactor()} ordered two-source cofactor comparisons including a singular vacuum")
    print(f"{check_center()} exact conditional clover-leaf weights at N=36, beta=4 log(36)")
    print(f"{check_origin_average()} native lag and origin terms with exact slice factors")
