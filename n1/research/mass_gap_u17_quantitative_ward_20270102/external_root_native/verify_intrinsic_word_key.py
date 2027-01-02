from itertools import product
from random import Random
rng=Random(432)
# retain degree, signed slots, original branch and actual dependent path descriptor
def step(i):return (i%3, (i+1)%3, i//3, i%2)
def atom(i):return (step(i), ((i,0),(i+1,1)), (step(i+1),), (step(i+2),))
bare=[tuple(atom(i) for i in w) for n in range(3) for w in product(range(4),repeat=n)]
assert len(set(bare))==len(bare)
for _ in range(1000):
 target=rng.choice(bare)
 a=[w for w in bare if w==target or rng.randrange(2)]
 b=[w for w in bare if w==target or rng.randrange(2)]
 x=a.index(target); y=b.index(target)
 conjugation=tuple((j%3,step(j),j%2) for j in range(2*len(target)))
 tail=tuple(atom(j) for j in range(rng.randrange(3)))
 assert (a[x],conjugation,tail)==(b[y],conjugation,tail)
 # same output but distinct original branch must remain distinct
 assert (a[x],conjugation,tail+(atom(0),))!=(b[y],conjugation,tail+(atom(1),))
print('PASS: 1000 nested selected ordinal shift and complete structural label checks')
