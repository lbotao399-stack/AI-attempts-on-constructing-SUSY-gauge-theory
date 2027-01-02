from itertools import product
from random import Random
rng=Random(3612)
subsets=[frozenset(s for s in range(2) if bits>>s&1) for bits in range(4)]
choices=list(product(subsets,repeat=2))
def valid(n,S,cs):
    if n==0:return not cs and not S
    if not cs:return False
    I,J=cs[0]
    return not I&J and I|J==S and valid(n-1,J,cs[1:])
count=0
for n in range(4):
    for length in range(4):
        found=[cs for cs in product(choices,repeat=length) if valid(n,frozenset(),cs)]
        expected=[((frozenset(),frozenset()),)*n] if length==n else []
        assert found==expected
        count+=16**length
for _ in range(500):
    n=rng.randrange(1,30)
    cs=tuple(rng.choice(choices) for k in range(n))
    assert not valid(n,frozenset(),cs) or cs==((frozenset(),frozenset()),)*n
print(f'PASS {count} exhaustive unmarked external split chains and 500 longer checks; empty roles preserved')
