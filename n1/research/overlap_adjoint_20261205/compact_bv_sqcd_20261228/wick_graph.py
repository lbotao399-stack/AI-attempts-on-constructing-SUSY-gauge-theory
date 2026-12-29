"""Finite labeled contraction recursion of wick_products.md.

Small examples only. An edge kernel takes the integer separation x_i-x_j.
Densities use the same counting convention as the original product. The
normalized measures enter when pairing the output against a test. The
integer Newton interpolation weights already cancel all cell factors.
"""
from dataclasses import dataclass
from fractions import Fraction
from functools import cache
from itertools import product
from math import comb, prod
from typing import Callable


@dataclass(frozen=True)
class Edge:
    i: int
    j: int
    weight: int
    kernel: Callable


def choose(n, k):
    """Generalized integral binomial coefficient."""
    if k < 0:
        return 0
    return comb(n, k) if n >= 0 else (-1)**k*comb(k-n-1, k)


def simplex(size, degree):
    if size == 0:
        yield ()
    elif degree >= 0:
        for first in range(degree+1):
            for p in simplex(size-1, degree-first):
                yield (first,)+p


def newton(offset, sample, degree):
    """Coefficient of f(sample) in its total-degree lattice Taylor jet at offset."""
    left = degree-sum(sample)
    if left < 0 or min(sample, default=0) < 0:
        return 0
    a = prod(choose(x, n) for x, n in zip(offset, sample, strict=True))
    return a*(-1)**left*choose(sum(offset)-sum(sample)-1, left)


def sub(a, b):
    return tuple(x-y for x, y in zip(a, b, strict=True))


def flatten(relative):
    return tuple(j for v in relative for j in v)


def partitions(vertices):
    """Each unordered disjoint family plus its singleton vertices."""
    if not vertices:
        yield ()
        return
    head = vertices[0]
    for tail in partitions(vertices[1:]):
        yield ((head,),)+tail
        for j, block in enumerate(tail):
            yield tail[:j]+((head,)+block,)+tail[j+1:]


def diameter2(points):
    return max(sum(x*x for x in sub(a, b)) for a in points for b in points)


def ball(dim, radius):
    return tuple(t for t in product(range(-radius, radius+1), repeat=dim)
                 if sum(x*x for x in t) <= radius*radius)


class Graph:
    """Counterterm calculator with compactly supported, user-specified cutoff.

    Supply an integral coordinate radius covering the cutoff in all relative
    variables. The cutoff must equal one on every forward sample used. To
    study scaling choose a fixed smooth physical cutoff with radius growing
    in lattice units. Self-pair removal precedes this calculation.
    """
    def __init__(self, count, edges, dim, radius, cutoff):
        if count < 1 or dim < 1 or radius < 0:
            raise ValueError("invalid graph parameters")
        self.vertices = tuple(range(count))
        self.dim, self.radius, self.cutoff = dim, radius, cutoff
        self.zero = (0,)*dim
        self.edges = tuple(edges)
        for e in self.edges:
            if (e.i not in self.vertices or e.j not in self.vertices
                    or e.i == e.j or not isinstance(e.weight, int)):
                raise ValueError("use weighted edges between distinct labels")
        self._points = ball(dim, radius)
        self.inner = cache(self.inner)
        self.eligible = cache(self.eligible)
        self.families = cache(self.families)
        self.counter = cache(self.counter)

    def inner(self, block):
        return tuple(e for e in self.edges if e.i in block and e.j in block)

    def degree(self, block):
        return sum(e.weight for e in self.inner(block))-(len(block)-1)*self.dim

    def eligible(self, block):
        if len(block) < 2 or self.degree(block) < 0:
            return False
        neighbors = {i: [] for i in block}
        for e in self.inner(block):
            neighbors[e.i].append(e.j)
            neighbors[e.j].append(e.i)
        if min(map(len, neighbors.values())) < 2:
            return False
        reached = {block[0]}
        while True:
            new = {j for i in reached for j in neighbors[i]}-reached
            if not new:
                return len(reached) == len(block)
            reached.update(new)

    def families(self, block):
        return tuple(parts for parts in partitions(block)
                     if parts != (block,) and
                     all(len(b) == 1 or self.eligible(b) for b in parts))

    def grid(self, block):
        for offsets in product(self._points, repeat=len(block)-1):
            pos = (self.zero,)+offsets
            weight = self.cutoff(pos)
            if weight:
                yield pos, weight

    def prepared(self, block, pos):
        if len(block) == 1:
            return 1
        x = dict(zip(block, pos, strict=True))
        value = 0
        for parts in self.families(block):
            product_of_cts = 1
            for subgraph in parts:
                if len(subgraph) >= 2:
                    offset = tuple(sub(x[i], x[subgraph[0]]) for i in subgraph[1:])
                    product_of_cts *= self.counter(subgraph).get(offset, 0)
            if product_of_cts:
                index = {i: j for j, group in enumerate(parts) for i in group}
                outside = (e.kernel(sub(x[e.i], x[e.j])) for e in self.inner(block)
                           if index[e.i] != index[e.j])
                value += product_of_cts*prod(outside)
        return value

    def counter(self, block):
        """Return the new total counterterm at this order in min-root coordinates."""
        if not self.eligible(block):
            return {}
        degree = self.degree(block)
        small = tuple(simplex(self.dim*(len(block)-1), degree))
        sums = {}
        for pos, weight in self.grid(block):
            data = weight*self.prepared(block, pos)
            if not data:
                continue
            for root in range(len(block)):
                rel = flatten(sub(z, pos[root]) for i, z in enumerate(pos) if i != root)
                for m in small:
                    coefficient = newton(rel, m, degree)
                    if not coefficient:
                        continue
                    sample = [m[i:i+self.dim] for i in range(0, len(m), self.dim)]
                    sample.insert(root, self.zero)
                    if self.cutoff(sample) != 1 or diameter2(sample) > self.radius**2:
                        raise ValueError("Taylor sample outside the unit cutoff plateau")
                    key = tuple(sub(s, sample[0]) for s in sample[1:])
                    sums[key] = sums.get(key, 0)-Fraction(coefficient, len(block))*data
        return {k: v for k, v in sums.items() if v}

    def reading(self, pos, block=None):
        if block is None:
            block = self.vertices
        rel = tuple(sub(s, pos[0]) for s in pos[1:])
        return self.prepared(block, pos)+self.counter(block).get(rel, 0)
