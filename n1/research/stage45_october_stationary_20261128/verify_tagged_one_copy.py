"""Rational replay of tagged one-copy identity in a joint coefficient algebra."""

from fractions import Fraction as F
from itertools import product

N = 6
VERTICES = tuple(range(N))
EDGES = tuple((i, (i+1) % N) for i in VERTICES)
BALLS = {i: {(i-1) % N, i, (i+1) % N} for i in VERTICES}
MARKED_EDGES = {0: 0, 3: 1}
SOURCE_EDGES = {0: (0, 1), 3: (2, 3), 5: (4, 5)}
PR = F(3, 4)
PROB = {1: PR, 3: 1-PR}
ZERO = (0, 0, 0)
ONE = {ZERO: F(1)}


def add(a, b):
    out = a.copy()
    for key, value in b.items():
        out[key] = out.get(key, 0) + value
        if not out[key]:
            del out[key]
    return out


def scale(a, s):
    return {key: value*s for key, value in a.items() if value*s}


def mul(a, b):
    out = {}
    for (x, y, mask), v in a.items():
        for (xx, yy, other), w in b.items():
            if x+xx > 2 or y+yy > 2 or mask & other:
                continue
            parity = sum((other & (bit-1)).bit_count()
                         for bit in (1 << k for k in range(6)) if mask & bit)
            key = (x+xx, y+yy, mask | other)
            out[key] = out.get(key, 0) + (-1 if parity % 2 else 1)*v*w
    return {key: value for key, value in out.items() if value}


def exp_single(x, y, mask, coefficient):
    if not coefficient:
        return ONE
    if mask:
        return {ZERO: F(1), (x,y,mask): coefficient}
    return {ZERO: F(1), (x,y,0): coefficient,
            (2*x,2*y,0): coefficient**2/2}


def prod(polys):
    acc = ONE
    for poly in polys:
        acc = mul(acc, poly)
    return acc


def site_weight(phi, tag):
    if phi == 1:
        return 1
    return 2 if tag == 0 else 0


def exact_edge(e, phi, tags):
    i,j = EDGES[e]
    rough = max(phi[i], phi[j]) > 1
    if not rough:
        p = (F(1,2), F(1,2))
        lam = (F(2,3), F(2,3))
        slopes = (F(3,2), F(3,2))
    elif tags[i] == tags[j]:
        p = (F(1), F(0))
        lam = (F(1,3), F(1,7))
        slopes = (F(4), F(-5))
    else:
        p = (F(1,4), F(3,4))
        lam = (F(1,2), F(2,5))
        slopes = (F(3), F(-4))
    body = sum(w*l for w,l in zip(p, lam))
    if e in MARKED_EDGES:
        is_x = int(MARKED_EDGES[e] == 0)
        is_y = 1-is_x
        baseline_slope = F(1,2)
        exact = {}
        ratio = {}
        for w,l,slope in zip(p, lam, slopes):
            exact = add(exact, scale(exp_single(is_x,is_y,0,slope), w*l))
            ratio = add(ratio, scale(exp_single(is_x,is_y,0,slope-baseline_slope), w*l/body))
        baseline = exp_single(is_x,is_y,0,baseline_slope)
        assert exact == scale(mul(baseline, ratio), body)
    else:
        baseline, ratio, exact = ONE, ONE, {ZERO:body}
    if e in SOURCE_EDGES:
        u,v = SOURCE_EDGES[e]
        source = exp_single(0,0,(1 << u) | (1 << v), F(phi[i]-phi[j]+2,7))
        old = exp_single(0,0,(1 << u) | (1 << v),F(1,7))
        correction = exp_single(0,0,(1 << u) | (1 << v),F(phi[i]-phi[j]+1,7))
        assert source == mul(old, correction)
    else:
        source, old, correction = ONE, ONE, ONE
    return mul(exact, source), scale(mul(ratio, correction), body)


def components(mask):
    unseen = {i for i in VERTICES if mask >> i & 1}
    answer = []
    while unseen:
        todo = [min(unseen)]
        unseen.remove(todo[0])
        current = set()
        while todo:
            i = todo.pop()
            current.add(i)
            near = {j for j in unseen if BALLS[i] & BALLS[j]}
            todo.extend(sorted(near))
            unseen.difference_update(near)
        answer.append(frozenset(current))
    return tuple(answer)


def collar(block):
    return set().union(*(BALLS[i] for i in block))


def precise_families():
    connected_masks = [mask for mask in range(1,1 << N) if len(components(mask)) == 1]

    def grow(previous, occupied, start):
        yield tuple(previous)
        for j in range(start, len(connected_masks)):
            block = components(connected_masks[j])[0]
            gamma = collar(block)
            if not occupied & gamma:
                yield from grow(previous+[block], occupied | gamma, j+1)

    return grow([], set(), 0)


def main():
    exact_total = {}
    framed_total = {}
    tested = 0
    zero_weights = 0
    disconnected_families = 0
    baseline = prod([
        exp_single(1,0,0,F(1,2)), exp_single(0,1,0,F(1,2)),
        *(exp_single(0,0,(1 << u) | (1 << v),F(1,7))
          for u,v in SOURCE_EDGES.values())
    ])
    weak = exp_single(0,0,(1 << 0) | (1 << 4),F(1,11))
    seen = set()
    for blocks in precise_families():
        bad = set().union(*blocks)
        mask = sum(1 << i for i in bad)
        assert mask not in seen
        seen.add(mask)
        assert set(blocks) == set(components(mask))
        gammas = [collar(block) for block in blocks]
        assert sum(map(len,gammas)) == len(set().union(*gammas))
        disconnected_families += len(blocks) > 1
        phi = tuple(3 if x in bad else 1 for x in VERTICES)
        for tags in product((0,1), repeat=N):
            weight = F(1)
            for x in VERTICES:
                weight *= PROB[phi[x]]*F(1,2)*site_weight(phi[x],tags[x])
            exact_edges, normalized_edges = zip(*(exact_edge(e,phi,tags) for e in VERTICES))
            if not weight:
                zero_weights += 1
            exact = scale(prod([*exact_edges, weak]),weight)
            exact_total = add(exact_total,exact)
            bad_weights = []
            used_edges = set()
            for block,gamma in zip(blocks,gammas):
                block_weight = F(1)
                for x in gamma:
                    factor = site_weight(phi[x],tags[x]) if x in block else 1
                    block_weight *= PROB[phi[x]]*F(1,2)*factor/PR
                local_factors = []
                for e in VERTICES:
                    ends = set(EDGES[e])
                    if ends & block:
                        assert ends <= gamma
                        assert e not in used_edges
                        local_factors.append(normalized_edges[e])
                        used_edges.add(e)
                bad_weights.append(scale(prod(local_factors),block_weight))
            exterior_volume = N-len(set().union(*gammas))
            exterior = F(1,2)**exterior_volume
            good_factors = []
            for e in set(VERTICES)-used_edges:
                assert not set(EDGES[e]) & bad
                good_factors.append(add(ONE,add(normalized_edges[e],scale(ONE,-1))))
            grouped = scale(prod([*bad_weights,*good_factors,weak]),PR**N*exterior)
            assert exact == mul(baseline,grouped)
            framed_total = add(framed_total,grouped)
            tested += 1
    assert seen == set(range(1 << N))
    assert exact_total == mul(baseline,framed_total)
    assert all((x,y,63) in exact_total for x,y in product(range(3),repeat=2))
    print(f"{len(seen)} exact compatible bad-set partitions; {disconnected_families} with disjoint bad blocks")
    print(f"{tested} exact tagged products; {zero_weights} include zero site weights")
    print(f"{len(exact_total)} exact joint coefficients, including all nine fully saturated marked coefficients")


if __name__ == "__main__":
    main()
