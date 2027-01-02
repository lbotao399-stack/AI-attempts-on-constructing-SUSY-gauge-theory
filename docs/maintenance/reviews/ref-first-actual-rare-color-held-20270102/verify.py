from itertools import product
from fractions import Fraction as F
n=0
# Native link permutation models a nontrivial physical cut;
# active and raw sets are on distinct coordinate rosters.
for N in (1,2,3,5):
 for cut in range(N):
  links=list(product(range(N),range(2)))
  for activeBits,rawBits in product(range(1<<min(len(links),5)),repeat=2):
   active={e for i,e in enumerate(links[:5]) if activeBits>>i&1}
   raw={e for i,e in enumerate(links[:5]) if rawBits>>i&1}
   paper=lambda e:((e[0]+cut)%N,e[1])
   columns={(paper(e),c) for e in active for c in range(3)}
   used={(paper(e),c) for e in active&raw for c in range(3)}
   if not used:continue
   holds=active&raw
   assert {((e[0]-cut)%N,e[1]) for e,c in columns}==active
   assert all(len({(paper(e),c) for c in range(3)} & used)==3 for e in holds)
   ordered=list(holds)+list(holds) # repeated original slots/keys
   E=set(ordered)
   inj={(paper(e),c) for e in E for c in range(3)}
   assert len(inj)==3*len(E) and inj<=used
   # One false event forces SOME prefix weight zero, even when
   # multiple variants share a physical representative.
   for fail in E:
    def chi(e):return F(1) if e==fail else F(1,2)
    p=F(1)
    for i,e in enumerate(ordered):
     prefix=F(1)
     for k in ordered[:i]: prefix*=chi(k)
     p*=(1-chi(e))*prefix
    assert p==0
    n+=1
print(f'exact actual active/Used color and rare-prefix cases {n}')
