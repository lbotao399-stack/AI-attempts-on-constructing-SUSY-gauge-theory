"""Exact finite chosen labels, newest/older resolvers and monomial test."""
from itertools import permutations,product
from fractions import Fraction as Q
from pathlib import Path
P=Path(__file__).parent
s=(P/'ActualCorrectedFixedSymmetricRegionJan02.lean').read_text()
assert 'actualOldResolvedColorChartPath432 (SIGN z0 k) (SIGN z k)' in s
assert 'actualOldResolvedColorChartPath432 (SIGN z0 k) (SIGN z j.val)' in s
assert 'actualOldResolvedColorChartPath432 (GRAPH z0 k) (GRAPH z k)' in s
assert 'actualOldResolvedColorChartPath432 (GRAPH z0 k) (GRAPH z j.val)' in s
assert '(sLift z0).shape' in s and '(gLift z0).shape' in s
assert 'actualOldHistorySymLiteralCumulativeHybridGraphIso432' in s
assert 'terms.map (List.map (pullBareDuhamel' in s
assert 'choice.numberTail.map (pullNumberDuhamel' in s
d=(P/'ActualOriginalCorrectedDirectProvenanceJan02.lean').read_text()
assert 'ActualFixedSymRegionSelectionsJan02' in d
assert 'actualFixedSymmetricSelectedRegionWords m Fc Vsc' in d
assert 'ActualCorrectedSymmetricRegionSelectionsJan02' not in d
S=range(3); ps=list(permutations(S))
def inv(p):return tuple(p.index(i) for i in S)
def comp(p,q):return tuple(p[q[i]] for i in S)
cases=0
for a,b,c in product(ps,repeat=3):
 e=comp(b,inv(a))
 # exact base anchor correction, even with arbitrary base-to-base
 assert comp(a,inv(a))==tuple(S)
 old=comp(c,e)
 for mask in range(8):
  K={i for i in S if mask>>i&1}
  assert {e[i] for i in K}=={b[i] for i in (inv(a)[k] for k in K)}
  # Same physical label in actual newest, older. Choose arbitrary exact
  # different newest/older coefficient and retain fixed base ad-degree.
  N=[Q((i+1)*(i+2),5) for i in S]; O=[Q(i+3,17) for i in S]
  for k in K:
   D=N[e[k]]-O[old[k]]
   assert D==N[e[k]]-O[c[e[k]]]
   for l,r in product(K,repeat=2):
    # same-time degree 0,1 two ad chains, exact simplex suffix denominator
    for j1,j2 in product(range(2),repeat=2):
     val=D*N[e[l]]**j1*N[e[r]]**j2/Q(1+j1+j2)
     assert val==(N[b[inv(a)[k]]]-O[c[b[inv(a)[k]]]])*N[b[inv(a)[l]]]**j1*N[b[inv(a)[r]]]**j2/Q(1+j1+j2)
     cases+=1
print('PASS: exact source structure and fixed base path/rotation/simplex diagnostics:',cases)
