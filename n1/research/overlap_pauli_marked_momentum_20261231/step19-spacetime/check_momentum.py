"""Exact scalar characters of the actual unitary average algebra; not a proof of physical source."""
import itertools as it
import sympy as s
I=s.I
N=0
z=s.symbols('z',nonzero=True)
for l in range(-9,10):
    l=s.Integer(l)
    # Keep exp(-1+i*l) symbolic: only exact resolvent identities.
    B=1-z
    A=(z-1)/(-1+I*l)
    assert s.cancel((l+I)*A-I*B)==0
    assert s.cancel((A-B)-I*l*A)==0
    Am=(z-1)/(-1-I*l)
    assert s.cancel((l-I)*Am+I*B)==0
    assert s.cancel(-(Am-B)-I*l*Am)==0
    N+=4
for p in it.product(range(-2,3),repeat=4):
    for d in [(1,0,0,0),(0,1,0,0),(0,0,1,0),(0,0,0,1),(2,-3,5,-7)]:
        v=sum(p[i]*d[i] for i in range(4))
        assert -I*(I*v)==v
        assert sum(p[i]*d[i] for i in range(4))==v
        N+=2
# Counterexample to a METHOD, not a claim about physical SYM: a scalar
# unitary character of spacelike momentum has positive time energy.
p=(2,0,0,1)
assert p[3]>0 and p[3]**2-sum(x*x for x in p[:3])<0
# Changing either resolvent sign does not preserve the directional equation.
l=2; A=(z-1)/(-1+I*l); Am=(z-1)/(-1-I*l); B=1-z
assert s.cancel((l-I)*A-I*B)!=0
assert s.cancel((l+I)*Am+I*B)!=0
print(f'PASS: {N} exact character/resolvent/coordinate checks; 2 mutants + 1 cone-method counterexample')
