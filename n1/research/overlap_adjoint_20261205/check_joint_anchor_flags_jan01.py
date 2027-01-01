#!/usr/bin/env python3
"""Exact finite reanchoring check for overlap-adjoint-20261205 (#305), C17/C18.

Li Botao, operator. OpenAI Codex GPT-6. Input c0acad9ce14bbab6b79b84128e6fcccfd19fa138.
Compare formal monomials of the original even entries, before evaluating their
coefficients. Each integer count is a multiplicity. Only marked regular terms
need moving, so an unchanged unmarked exponential factors out. No bound on
the scale dependence of a norm is tested here.
"""
from collections import Counter
from itertools import combinations
from math import prod
from random import Random
from typing import NamedTuple


class Entry(NamedTuple):
    x: int                  # old site mask X
    plus: int               # required site mask X+
    flags: int              # J, empty for a regular entry
    labels: int             # separate bits for original source positions


def subsets(rows):
    for size in range(len(rows) + 1):
        yield from combinations(rows, size)


def original(rows, failed):
    """Brute force subsets, with the open tests of Startup (1) on old X."""
    result = Counter()
    allowed = [i for i, row in enumerate(rows) if failed & row.x == row.flags]
    for chosen in subsets(allowed):
        used = sites = supplied = 0
        for i in chosen:
            a = rows[i]
            if used & a.labels or (a.flags and sites & a.x):
                break
            used |= a.labels
            if a.flags:
                sites |= a.x
                supplied |= a.flags
        else:
            if supplied == failed:
                result[chosen] += 1
    return result


def connected(supports):
    reached = supports[0]
    while True:
        before = reached
        for x in supports:
            if x & reached:
                reached |= x
        if before == reached:
            return all(x & reached for x in supports)


def components(rows, control=None):
    """Construct the new packing list once, independently of the actual D."""
    result = []
    for ids in subsets(range(len(rows))):
        items = [rows[i] for i in ids]
        packing = [a for a in items if a.flags]
        lost = [a for a in items if not a.flags]
        if not packing or (lost and control == 'drop lost terms'):
            continue
        if any(a.labels & b.labels for a, b in combinations(items, 2)):
            continue
        if any(a.x & b.x for a, b in combinations(packing, 2)):
            continue
        flags = sum(a.flags for a in packing)  # disjoint by the previous test
        if any(a.x & flags or not ((a.plus & ~a.x) & flags) for a in lost):
            continue
        spans = [a.x if a.flags and control == 'old K graph' else a.plus
                 for a in items]
        if not connected(spans):
            continue
        sites = 0
        for a in items:
            sites |= a.x if a.flags and control == 'old K support' else a.plus
        # A decoration with two suppliers is one decoration, even if the
        # suppliers come from two distinct original exceptional entries.
        copies = 1
        if control == 'count owners':
            copies = prod(sum(bool(a.plus & b.flags) for b in packing) for a in lost)
        result.append((ids, sites, flags, sum(a.labels for a in items), copies))
    return result


def regrouped(rows, records, failed):
    """Pack by least uncovered flag, then multiply by the regular exponential."""
    result = Counter()

    def pack(missing, sites, labels, chosen, count):
        if missing:
            first = missing & -missing
            for ids, x, flags, marks, copies in records:
                if not (first & flags) or x & failed != flags:
                    continue
                if x & sites or marks & labels:
                    continue
                pack(missing ^ flags, sites | x, labels | marks, chosen + ids, count * copies)
            return
        terms = [(labels, chosen)]
        for i, a in enumerate(rows):
            if not a.flags and not (a.plus & failed):
                terms += [(used | a.labels, ids + (i,)) for used, ids in terms
                          if not (used & a.labels)]
        for _, ids in terms:
            result[tuple(sorted(ids))] += count

    pack(failed, 0, 0, (), 1)
    return result


def check(rows, n_sites, controls=False):
    for a in rows:
        if (not a.x or a.x & ~a.plus or a.plus >> n_sites or a.flags & ~a.x
                or (not a.labels and (not a.flags or a.x != a.plus))):
            raise AssertionError(('bad fixture', a))
    records = components(rows)

    def covers_anchors(entries):
        return all(not (rows[i].plus & ~x) for ids, x, _, _, _ in entries for i in ids)

    if not covers_anchors(records):
        raise AssertionError('lost an anchor')
    expected = [original(rows, d) for d in range(1 << n_sites)]
    for d, value in enumerate(expected):
        found = regrouped(rows, records, d)
        if found != value:
            raise AssertionError((rows, d, value - found, found - value))
    if controls:
        if covers_anchors(components(rows, 'old K support')):
            raise AssertionError('missing marked K anchor went undetected')
        for fault in ('drop lost terms', 'old K graph', 'count owners'):
            wrong = components(rows, fault)
            if all(regrouped(rows, wrong, d) == v for d, v in enumerate(expected)):
                raise AssertionError(('undetected control', fault))
    return len(expected)


def main():
    # Two regular decorations share a supplier. One sees a second supplier.
    # The marked K entries at sites 0 and 1 acquire overlapping new supports
    # on site 3, where there need be no flag. Some source sets overlap too.
    fixed = [
        Entry(0b10000, 0b10011, 0, 0b000011),
        Entry(0b00100, 0b00101, 0, 0b000100),
        Entry(0b00001, 0b00101, 0, 0b001010),
        Entry(0b00001, 0b01001, 1, 0b010000),
        Entry(0b00010, 0b01010, 2, 0b100000),
        Entry(0b00111, 0b01111, 3, 0b001000),
        Entry(0b00101, 0b00101, 1, 0),
    ] + [Entry(1 << i, 1 << i, 1 << i, 0) for i in range(5)]
    total = check(fixed, 5, controls=True)
    rng = Random(305)
    for _ in range(32):
        rows = [Entry(1 << i, 1 << i, 1 << i, 0) for i in range(5)]
        for j in range(6):
            point = 1 << rng.randrange(5)
            x = point | (rng.randrange(32) & rng.randrange(32))
            flags = 0 if j < 3 else point | (x & rng.randrange(32))
            labels = (1 << j) | (1 << rng.randrange(6))
            rows.append(Entry(x, x | rng.randrange(32), flags, labels))
        total += check(rows, 5)
    print(f'PASS  {total} flag sets over 33 models, formal coefficients and 4 controls')


if __name__ == '__main__':
    main()
