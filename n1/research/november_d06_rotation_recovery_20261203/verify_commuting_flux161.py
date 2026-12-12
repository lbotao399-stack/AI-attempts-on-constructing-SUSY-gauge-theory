#!/usr/bin/env python3
"""Exact check in units of 4pi (turns), no floating trigonometry."""
from fractions import Fraction as Q
from itertools import product
from pathlib import Path
from hashlib import sha1
import sys

scope, packet = map(Path, sys.argv[1:3])
for p, expected in [
    (scope / "actual_quantitative_maxwell.md", "501831e0ab5fa1987532bb0e93731e3199a712a7"),
    (packet / "literal_flat_maxwell160.md", "0826684d33eeaa6944e099370c4fe84be869b6dc"),
]:
    data = p.read_bytes()
    assert sha1(f"blob {len(data)}\0".encode() + data).hexdigest() == expected

nt = ns = 0
for n in (4, 6, 8, 10, 12, 16):
    for k in (1, 2, 3):
        b = Q(k, n*n)
        def link(i, x, y):
            return (-b*n*y if x == n-1 else Q(0)) if i == 0 else b*x
        def phase(x, y, a, c):
            return (sum((link(0, (x+d) % n, y) -
                         link(0, (x+d) % n, (y+c) % n)
                         for d in range(a)), Q(0)) +
                    sum((link(1, (x+a) % n, (y+d) % n) -
                         link(1, x, (y+d) % n)
                         for d in range(c)), Q(0)))
        for x, y in product(range(n), repeat=2):
            assert (phase(x, y, 1, 1)-b).denominator == 1
            nt += 1
            for j in range(1,n+1):
                assert (phase(x, y, 1, j)-b*j).denominator == 1
                assert (phase(x, y, j, 1)-b*j).denominator == 1
                assert phase(x, y, 1, j) == -phase(x, (y+j) % n, 1, n-j) + phase(x, y, 1, n)
                ns += 2
        for ell in range(1, n):
            assert phase(0,0,ell,ell) == b*ell*ell
assert Q(1,2)**4/36-Q(1,2)**6/1080>Q(1,600)
print("PASS pins=2 plaquette_angles=",nt," strip_angles=",ns," exact adjoint remainder guard")
