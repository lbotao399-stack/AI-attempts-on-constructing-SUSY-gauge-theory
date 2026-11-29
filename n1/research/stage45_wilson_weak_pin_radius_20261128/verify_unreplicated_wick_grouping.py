"""Exact rational replay of primitive, endpoint and covariance-path grouping."""

from fractions import Fraction as Q
from itertools import combinations, product


INTERNAL = 6
ORIGIN = (0, 1, 2, 3, 4, 5)
MASK_INTERNAL = (1 << INTERNAL) - 1


def mask(*indexes):
    return sum(1 << index for index in indexes)


def indices(bits):
    return tuple(index for index in range(bits.bit_length()) if bits >> index & 1)


def wedge(left, right):
    if left & right:
        return 0, 0
    swaps = sum((right & ((1 << index)-1)).bit_count() for index in indices(left))
    return left | right, (-1) ** swaps


def add(polynomial, key, value):
    polynomial[key] = polynomial.get(key, Q(0)) + value
    if not polynomial[key]:
        del polynomial[key]


def mul(a, b):
    out = {}
    for (left, c), (right, d) in product(a.items(), b.items()):
        both, sign = wedge(left,right)
        if sign:
            add(out,both,c*d*sign)
    return out


def polynomial_product(items):
    result = {0:Q(1)}
    for item in items:
        result = mul(result,item)
    return result


def powerset(seq):
    return (sel for n in range(len(seq)+1) for sel in combinations(seq,n))


def components(supports):
    todo = set(range(len(supports)))
    while todo:
        seed = min(todo)
        todo.remove(seed)
        current = {seed}
        frontier = [seed]
        while frontier:
            i = frontier.pop()
            linked = {j for j in todo if supports[i] & supports[j]}
            current.update(linked)
            todo -= linked
            frontier.extend(linked)
        yield tuple(sorted(current))


def pairing_sign(slots, pairs):
    order = [slot for edge in sorted(pairs) for slot in edge]
    assert sorted(order) == list(slots)
    return (-1) ** sum(a > b for i,a in enumerate(order) for b in order[i+1:])


def find_matchings(slots):
    if not slots:
        yield ()
    elif len(slots) % 2 == 0:
        first = slots[0]
        for k,second in enumerate(slots[1:],1):
            if (first,second) in COV:
                for tail in find_matchings(slots[1:k]+slots[k+1:]):
                    yield ((first,second),)+tail


# Each signed covariance entry has separate path labels. In particular
# the edge 0→5 can overlap the inner edge 2→3 without any shared endpoint.
COV = {
    (0,5): ((Q(2,3), frozenset(range(6))),),
    (2,3): ((Q(-1,5), frozenset({2,3})),),
    (0,2): ((Q(2,7), frozenset({0,1,2})),
             (Q(3,7), frozenset({0,1,2,3}))),
    (1,4): ((Q(-3,11), frozenset({1,2,3,4})),),
    (1,3): ((Q(1,7), frozenset({1,2,3})),),
    (3,5): ((Q(4,9), frozenset({3,4,5})),),
    (2,4): ((Q(1,3), frozenset({2,3,4})),),
}

# Each list contains the alternatives of ONE original Mayer label.
# First label's second alternative is the exact supported mean shift.
# First and second labels overlap at ξ0, whose repeated product vanishes.
LABELS = [
    [(frozenset({0}), mask(0,6), Q(2,5)),
     (frozenset(range(6)), mask(6,12), Q(1,9))],
    [(frozenset({0,1}), mask(0,1), Q(3,8))],
    [(frozenset({2}), mask(2,7), Q(4,5))],
    [(frozenset({3}), mask(3,8), Q(5,7))],
    [(frozenset({4}), mask(4,9), Q(3,5))],
    [(frozenset({5}), mask(5,10), Q(-5,11))],
    [(frozenset({1,2}), mask(1,2,6,11), Q(2,3))],
]


def direct():
    whole = polynomial_product([{0:Q(1), **{bits:c for _,bits,c in label}}
                                for label in LABELS])
    out = {}
    for bits,coefficient in whole.items():
        slots = indices(bits & MASK_INTERNAL)
        for matching in find_matchings(slots):
            score = coefficient * pairing_sign(slots,matching)
            for edge in matching:
                score *= sum(c for c,_ in COV[edge])
            add(out,bits >> INTERNAL,score)
    return out


def grouped_activities():
    result = {}
    middle_collisions = 0
    competing_shifts = 0
    for labels in powerset(LABELS):
        if not labels:
            continue
        for selected in product(*labels):
            bases = tuple(components([s for s,_,_ in selected]))
            parent = {}
            base_supports = []
            base_monomials = []
            for i,group in enumerate(bases):
                support = frozenset().union(*(selected[k][0] for k in group))
                poly = polynomial_product({selected[k][1]:selected[k][2]}
                                          for k in group)
                if not poly:
                    break
                assert len(poly) == 1
                bits,scalar = next(iter(poly.items()))
                for slot in indices(bits & MASK_INTERNAL):
                    assert slot not in parent
                    parent[slot] = i
                base_supports.append(support)
                base_monomials.append({bits:scalar})
            else:
                slots = tuple(sorted(parent))
                for pairs in find_matchings(slots):
                    for paths in product(*(COV[edge] for edge in pairs)):
                        endpoint_links = [{i} for i in range(len(bases))]
                        for l,r in pairs:
                            endpoint_links[parent[l]].add(parent[r])
                            endpoint_links[parent[r]].add(parent[l])
                        endpoint_groups = tuple(components(endpoint_links))
                        full_supports = []
                        factored = []
                        for group in endpoint_groups:
                            local = polynomial_product(base_monomials[i] for i in group)
                            if not local:
                                break
                            both,weight = next(iter(local.items()))
                            local_pairs = []
                            full = frozenset().union(*(base_supports[i] for i in group))
                            for edge,(cost,path) in zip(pairs,paths):
                                if parent[edge[0]] in group:
                                    assert parent[edge[1]] in group
                                    full |= path
                                    weight *= cost
                                    local_pairs.append(edge)
                            weight *= pairing_sign(indices(both & MASK_INTERNAL),local_pairs)
                            full_supports.append(full)
                            factored.append({both >> INTERNAL:weight})
                        else:
                            merged = tuple(components(full_supports))
                            middle_collisions += len(merged) < len(endpoint_groups)
                            competing_shifts += sum(len(base)>1 for base in bases)
                            raw = polynomial_product(base_monomials)
                            rhs = polynomial_product(factored)
                            if raw:
                                bits,weight = next(iter(raw.items()))
                                weight *= pairing_sign(slots,pairs)
                                for cost,_ in paths:
                                    weight *= cost
                                assert rhs == {bits >> INTERNAL:weight}
                            else:
                                assert not rhs
                            if len(merged) == 1 and rhs:
                                support = frozenset().union(*full_supports)
                                term, coefficient = next(iter(rhs.items()))
                                add(result.setdefault(support,{}),term,coefficient)
    assert middle_collisions and competing_shifts
    return result,middle_collisions


def polymer_partition(activities):
    out = {}
    for family in powerset(list(activities)):
        if sum(map(len,family)) != len(frozenset().union(*family)):
            continue
        for term,weight in polynomial_product(activities[s] for s in family).items():
            add(out,term,weight)
    return out


def main():
    activities,collisions = grouped_activities()
    exact = direct()
    assert polymer_partition(activities) == exact
    print(f"All {len(exact)} nonzero external coefficients and both expansions agree.")
    print(f"Checked {collisions} cases with covariance path merges beyond endpoint clusters.")


if __name__ == "__main__":
    main()
