"""Supplementary exact checks of the proof notes and immutable precedents."""
from pathlib import Path
import json
import hashlib
import sys
from fractions import Fraction as Q

here = Path(__file__).resolve().parent
base = Path(sys.argv[1]) if len(sys.argv) > 1 else here.parents[3]
for f, item in json.loads((here/'precedents.json').read_bytes()).items():
    raw = (base/f).read_bytes()
    assert hashlib.sha1(f'blob {len(raw)}\0'.encode()+raw).hexdigest() == item['blob']
    assert hashlib.sha256(raw).hexdigest() == item['sha256']
print('Additional pinned precedents', 3)

# Reproduce the two checks printed in the single Python fence of Opening.md.
code = (here/'Opening.md').read_text().split('```python\n')
assert len(code) == 2
exec(compile(code[1].split('```')[0], 'Opening.md', 'exec'), {})

# Check the support-parity warning on algebraic data, not a gauge field.
from itertools import combinations_with_replacement
from math import prod
count = 0
for q in range(4):
    for xs in combinations_with_replacement([Q(1,4),Q(1,2),Q(3,4),Q(1)],3):
        sigma = [Q(0)]*q + [x for y in xs for x in (y,y)]
        for h in range(2):
            c = prod(y*y for y in xs) if q == h else 0
            H = prod(sigma[h+1:])
            if q % 2 == h:
                assert c == sigma[h]*H
            if q == 1 and h == 0:
                assert c == 0 and H > 0
            count += 1
print('Unrestricted parity slots', count)

# a=1/32, d=1, N=32 in the integer power formula, both h.
# e lies in (2.71, 2.72) by the exponential series.
V = 32**4
p = 17
assert Q(272,100)**(p-1) < 12*V < Q(271,100)**p
for h in range(2):
    w = Q(1,32)**(h+1)
    # At the on-scale tie x=w, verify e^-2 <= (1-w^2)^(1/w^2)
    # by Bernoulli on three equal-length pieces rounded up.
    T = int(1/(w*w))
    N = (T+2)//3
    assert (1-N*w*w)**3 > (Q(100,271))**2
    assert 3*N >= T and 3*V < Q(271,100)**p
    for j in range(4):
        x = w / 2**j
        Tj = T*4**j
        assert Tj*x*x == 1
        assert 2**j*x == w
print('Integer dyadic ties checked in both parities')

# Same-height cancellation in the occupied mixed block.
from sympy import Matrix, eye, symbols, simplify, sqrt
c = symbols('c', positive=True)
s = sqrt(1-c**2)
R = Matrix([[c,s],[s,-c]])
assert simplify(R*R) == eye(2)
u = c*((eye(2)+R)/2)[0,0]
v = -c*((eye(2)-R)/2)[0,0]
assert simplify(u+v) == c**2 and simplify(u-v) == c
print('Grouped and ungrouped same-height polynomials verified')
