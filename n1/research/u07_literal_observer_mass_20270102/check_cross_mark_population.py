"""Exact finite external-chain and local population diagnostics."""
from itertools import product
from functools import reduce
from operator import or_
def union(xs):return reduce(or_,xs,0)
def valid(I,chain):
    for B,C in chain:
      if B&C or B|C!=I:return False
      I=C
    return I==0
checked=0; good=0
for m,n in [(1,4),(2,3),(3,3)]:
  sets=range(1<<m)
  valid_set=set()
  for flat in product(sets,repeat=2*n):
    chain=tuple(zip(flat[::2],flat[1::2]))
    I=union(B for B,C in chain)
    g=valid(I,chain)
    want=g
    choices=[J for J in sets if valid(J,chain)]
    assert choices==([I] if g else [])
    assert g==(all(not B&D for i,(B,C) in enumerate(chain) for D,_ in chain[i+1:]) and
               all(C==union(D for D,_ in chain[i+1:]) for i,(B,C) in enumerate(chain)))
    checked+=1
    if g:valid_set.add(chain);good+=1
  for fibers in product(range(2),repeat=n):
    vals={}
    for chain in valid_set:
      for c in range(2):
        word=tuple((i,B) for i,(B,C) in enumerate(chain) if fibers[i]==c)
        vals.setdefault(c,{}).setdefault(word,set()).add(union(B for B,C in chain))
    for c in range(2):
      for word,oldIs in vals[c].items():
        I=union(B for i,B in word)
        # Every local label is represented by all legal completions whose
        # outside labels may vary; only the local first sets enter its key.
        outside=sum(f!=c for f in fibers)
        assert oldIs=={J for J in sets if J&I==I and (outside or J==I)}
    for u,v in product(vals[0],vals[1]):
      I0=union(B for i,B in u);I1=union(B for i,B in v)
      if I0&I1: continue
      firsts=[B for i,B in sorted(u+v)]
      chain=tuple((B,union(firsts[i+1:])) for i,B in enumerate(firsts))
      assert chain in valid_set and valid(I0|I1,chain)
print(f'PASS: {checked} exact possible original chains, {good} uniquely valid; all two-fiber compatible recombinations and distinct cross-I projections')
