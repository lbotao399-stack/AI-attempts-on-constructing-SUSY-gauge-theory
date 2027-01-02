"""Exact finite label-square and scalar anchor diagnostic, no native Lean claim."""
from itertools import permutations,product
from fractions import Fraction
from pathlib import Path
P=Path(__file__).parent
R=lambda x:(P/x).read_text()
cut=R('ActualCorrectedSymCurrentProductSquareJan02.lean')
assert "hP:=actualOldHistorySymmetricProjectionShapeSquare432 hs Y Y'" in cut
assert "GS X X'" in cut and "GA X X'" in cut
rec=R('ActualCorrectedSymWickShapeSquareJan02.lean')
assert 'series (fun n=>pow hE n)' in rec and "hP:=actualOldHistorySymmetricProjectionShapeSquare432 hs Y Y'" in rec
for name in ['ActualCorrectedSymSharpWickReadJan02','ActualCorrectedSymGraphShapeReadJan02','ActualCorrectedSymTrialFlatContourReadJan02']:
 s=R(name+'.lean')
 assert 'actualOldHistoryFlatStationaryAgreement432' in s and 'ShapeSquareJan02' in s
 assert 'W0' in s or 'FG' in s or 'pair z z' in s
s=R('ActualCorrectedSymContourReadJan02.lean')
assert 'actualCorrectedSymContourResolventShapeSquareJan02' in s and 'transportA' in s
s=R('ActualCorrectedSymScalarLabelJan02.lean')
assert 'rootEquiv A z0 agree H z0).symm.toEmbedding' in s
assert 'selectedRootKeep_atBase' in s and 'selectedLogReadFromAnchor' in s
s=R('ActualOriginalMeasuredSymmetricReadJan02.lean')
assert 'D.column D.compatible D.incoming D.coarse' in s
assert 'actualMeasuredSymmetricTrialPairSquare' in s and 'actualCorrectedSymTrialRootLogDifferenceReadEqJan02' in s
for file in ('ActualOriginalCorrectedDirectProvenanceJan02.lean','ActualOriginalCorrectedUsedNumericJan02.lean'):
 s=R(file)
 assert 'variable (hW:' not in s and 'variable (hG:' not in s and 'variable (hCL:' not in s
 assert 'variable (sShape:' not in s and 'variable (sWeight:' not in s
 assert 'actualMeasuredSymmetricWickRead' in s and 'actualMeasuredSymmetricGraphRead' in s and 'actualMeasuredSymmetricContourRead' in s
 assert 'selectedRootKeep' in s and 'selectedLogWeight' in s
# A raw/flat commutative square on the actual shape can act by any
# leaf permutation (e.g. a stored prior label permutation). Prove
# the pointwise path square, including through independent products
# in residual powers, and scalar base anchor if base self not identity.
S=range(3); ps=list(permutations(S))
def inv(p): return tuple(p.index(i) for i in S)
def comp(p,q): return tuple(p[q[i]] for i in S)
def fn(p,x): return tuple(p[i] for i in x)
cases=0
for a,b,c in product(ps,repeat=3):
 # raw->target = a; raw->flat = b; target->flat' = c;
 # flat->flat' necessarily c a b^-1.
 d=comp(comp(c,a),inv(b))
 for k in range(5):
  for w in product(S,repeat=k):
   assert fn(d,fn(b,w))==fn(c,fn(a,w))
   cases+=1
 # arbitrary baseKeep and nontrivial base map, exact inverse anchor:
 for mask in range(8):
  K={i for i in S if (mask>>i)&1}
  anchor={inv(a)[i] for i in K}
  assert {a[i] for i in anchor}==K
  old=tuple(sorted(K))
  rawreads=[('raw',inv(a)[i]) for i in S]
  flatreads=[('flat',inv(b)[i]) for i in S]
  weights=[Fraction(i+1,7) for i in S]
  for i in K:
   p=inv(a)[i]; q=c[p]
   assert q in {c[j] for j in anchor}
   # paths read through common anchor; coefficients need not agree on
   # different charts unless the literal read predicate holds.
   v=(('raw',p),('flat',b[p]),weights[p])
   assert v==(rawreads[i],flatreads[b[b[p]]],weights[inv(c)[q]])
   cases+=1
print('PASS: source-structure and exact path-square/anchor diagnostics',cases)
