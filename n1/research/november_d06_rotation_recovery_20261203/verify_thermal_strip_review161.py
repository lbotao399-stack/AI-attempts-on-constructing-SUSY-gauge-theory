#!/usr/bin/env python3
"""Independent exact topology/product check, not a Gibbs or spectral proof."""
from fractions import Fraction as Q
from hashlib import sha1
from itertools import product
from pathlib import Path
import sys

scope, author, r74 = map(Path, sys.argv[1:])
pins = {
    scope / 'clip_entropy134.md': '910b34a068585baa255d1135b4571d86ac7204f4',
    scope / 'collective134.md': '97ad7d945335f44be0571344c4142ff9559f9e96',
    scope / 'mask_gap154.md': '199289fca28db4431575d9f1cfdf02c29449ab5c',
    scope / 'mask_gap_review154.md': '6f163c716e4761f1edce4de00e525286f8649507',
    scope / 'literal_flat_maxwell160.md': '0826684d33eeaa6944e099370c4fe84be869b6dc',
    author: '848aaf6609341d39c1dfa37cbdbad0c9c192b6f9',
    r74: 'be4e1b97b58210697fd03a5f1034b26dd486e17d',
}
for f, want in pins.items():
    data = f.read_bytes()
    assert sha1(f'blob {len(data)}\0'.encode() + data).hexdigest() == want, f

# Real quaternion coefficients are exact; Q8 inputs are genuinely noncommuting.
ONE = (1, 0, 0, 0)
IQ = (0, 1, 0, 0)
JQ = (0, 0, 1, 0)
KQ = (0, 0, 0, 1)
BASIS = (ONE, IQ, JQ, KQ)
Q8 = BASIS + tuple(tuple(-a for a in p) for p in BASIS)
ZERO = (0, 0, 0, 0)
def mul(u, v):
    a, b, c, d = u
    x, y, z, w = v
    return (a*x-b*y-c*z-d*w, a*y+b*x+c*w-d*z,
            a*z-b*w+c*x+d*y, a*w+b*z-c*y+d*x)
def inv(u):
    return tuple(u[i] if i == 0 else -u[i] for i in range(4))
def scale(a, u):
    return tuple(a*x for x in u)
def add(u,v):
    return tuple(x+y for x,y in zip(u,v))
def word(xs):
    out = ONE
    for x in xs:
        out = mul(out,x)
    return out

n_faces = n_words = 0
for N in (4, 6, 8):
    def step(x, d, k=1):
        return tuple((u+k*(l==d))%N for l,u in enumerate(x))
    for i,j in ((0,1),(0,2),(0,3),(1,2),(1,3),(2,3)):
        for root in ((0,0,0,0),(N-1,1,N-1,N-1)):
            for L in range(1, N):
                selected = {(step(root,j,k),j) for k in range(L)}
                assert len(selected)==L
                for x in product(range(N),repeat=4):
                    for d1 in range(4):
                        for d2 in range(d1+1,4):
                            face = {(x,d1),(x,d2),(step(x,d1),d2),(step(x,d2),d1)}
                            assert len(face & selected)<=1
                            n_faces += 1
                bottom = Q8[(j + L) % 8]
                top = Q8[(i + L + 2) % 8]
                left = tuple(Q8[(i+k+2*L)%8] for k in range(L))
                right = tuple(Q8[(j+3*k+L)%8] for k in range(L))
                # G(x)=U(tree 0->x) makes stored tree edges identity by G(x)U(x,y)G(y)^-1.
                # On the top link this must be the boundary in its literal order.
                left_tree = word(left)
                right_tree = word((bottom,) + right)
                assert word((left_tree,top,inv(right_tree))) == word(
                    left + (top,) + tuple(map(inv,reversed(right))) + (inv(bottom),))
                n_words += 1

n_order = 0
assert mul(IQ,JQ)!=mul(JQ,IQ)
for reverse1,reverse2 in product((False,True),repeat=2):
    choices1 = tuple(map(inv, (ONE, IQ, KQ))) if reverse1 else (ONE, IQ, KQ)
    choices2 = tuple(map(inv, (JQ, ONE, IQ))) if reverse2 else (JQ, ONE, IQ)
    w1, w2 = (Q(1,6),Q(1,3),Q(1,2)), (Q(1,5),Q(2,5),Q(2,5))
    def mean(weights, vals):
        acc = ZERO
        for w,v in zip(weights,vals):
            acc = add(acc,scale(w,v))
        return acc
    for fixed1,fixed2,fixed3 in product(Q8,repeat=3):
        actual = ZERO
        for s,t in product(range(3),repeat=2):
            actual = add(actual, scale(w1[s]*w2[t],
                         word((fixed1,choices1[s],fixed2,choices2[t],fixed3))))
        expected = word((fixed1,mean(w1,choices1),fixed2,mean(w2,choices2),fixed3))
        assert actual==expected
        n_order += 1
print(f'PASS {len(pins)} exact pins, {n_faces} periodic mask/face tests, '
      f'{n_words} rooted-width-one identities, {n_order} weighted noncommuting path tests')
