"""Exact algebra and source-structure diagnostic, not Lean or native fit replay."""
from fractions import Fraction as Q
from itertools import permutations, product
from pathlib import Path
P=Path(__file__).parent
read=lambda f:(P/f).read_text()
c=read("ActualCorrectedSymmetricCompressionJan02.lean")
w=read("ActualCorrectedSymmetricWickJan02.lean")
m=read("ActualOriginalMeasuredSymmetricGraphJan02.lean")
r=read("ActualCorrectedSymmetricRegionJan02.lean")
d=read("ActualOriginalCorrectedDirectProvenanceJan02.lean")
b=read("ActualOriginalCorrectedUsedNumericJan02.lean")
original=read("original_raw_full.lean")
assert 'SymCurrentP0432 hs F cutF η K a rF' in c and 'SymCurrentB432 hs F cutF η K a rF Gin' in c
assert 'actualOldHistoryCurrentS432 s X cutF a rX' in c
assert 'actualOldHistoryCellCorrectorBank432 (M:=M) hs s zz X cutF rX a' in c
assert 'actualOldHistorySymmetricProjectionIso432 hs F F\' cutF η K a rF rF\' 1' in c
assert 's.L X rX a' in c
assert 'SymCurrentP1432 hs Vs cutF η K a rVs' in w
assert 'raw with P:=P1,Pc:=' in w and 'actualOldHistoryFreeParticleEndBank432 hs s X cutF rX a' in w
assert 'actualOldHistoryFreeHoleEndBank432 hs s X cutF rX a' in w
assert "actualCorrectedSymCompressionResolventBetweenIsoJan02 hs s X X F F Ustar Ustar" in w
assert 'C.spinHs C.spinStep' in m and 'priorActualMeasuredStationary T' in m and 'outgoingActualMeasuredStationary T W coarse' in m
assert 'z z 0 0).shape' in m and 'rX rF rC Gin z' in m
assert 'actualOldHistorySymLiteralCumulativeHybridSignBank432' in r and 'actualOldHistorySymLiteralCumulativeHybridGraphBank432' in r
assert 'measuredToHistory C.Gin' in r and 'actualOldPricedDressedRegionWord432' in r
assert 'actualCorrectedSymmetricSelectedRegionWords m Fc Vsc' in d
assert 'hRegionComplete' in d and 'regionOf e=none→Fc z e=Vsc z e' in d
assert 'variable (regions:List' not in d and 'variable (pairCL:' not in d+b
assert 'ordinaryMaskedSymmetricTrialFlatShape' in d+b
for f in (c,w,m,d,b):
    assert 'actualHistoryOrdinary' not in f and 'actualMeasuredVariableMaskedBank' not in f
def span(s, start, end):
    return s.split(start,1)[1].split(end,1)[0].strip()
for a,z in [('local notation "Vs"','variable (d0'),('local notation "Ratio"','local notation "Rraw"')]:
    assert span(original,a,z)==span(d,a,z)
assert span(original,'actualOldLaterProvenanceConditional432','end Occupied') == span(d,'actualOldLaterProvenanceConditional432','end Occupied')
for f in (c,w,m,r,d,b):
    assert not any(ord(x)<32 and x not in '\n\t\r' for x in f)
# 384 signed-axis channels: averaging signed coefficients before absolute and
# per-channel finite kept sum differ even in a rational scalar test.
channels=list(product(permutations(range(4)),product([-1,1],repeat=4)))
assert len(channels)==384
cases=0
for k in range(1,17):
    vals=[Q(k*(sg[0]+2*sg[1]),7+perm[0]) for perm,sg in channels]
    assert sum(vals)==0
    assert sum(map(abs,vals))>0
    assert sum(vals[:192])==0 # full sign group of each spatial permutation
    cases+=len(channels)
# One ordered original region telescope with unchanged off-region values.
for n in range(1,9):
 for mask in range(1<<n):
    u=[Q(i+1,3) for i in range(n)]
    v=[u[i]+Q(2*i+1,7) if mask>>i&1 else u[i] for i in range(n)]
    active=[i for i in range(n) if mask>>i&1]
    f=lambda x:sum(x)**3+sum(t*t for t in x)
    cur=u[:]; delta=Q(0)
    for i in active:
      old=f(cur);cur[i]=v[i];delta+=old-f(cur)
    assert cur==v and delta==f(u)-f(v)
    cases+=1
print('PASS: exact source-structure comparison, 384-channel cancellation, regional telescopes:',cases,'diagnostics')
