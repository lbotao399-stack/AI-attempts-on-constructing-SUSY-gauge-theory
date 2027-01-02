import ActualOldNativePhysicalPostRootRegistration432
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 400000
variable {n m:ℕ}[NeZero n][NeZero m]{Read:Type}
variable (L:ℕ)(hL:0<L)(hn:n=L*m)(p:ActualOldNativeHeldPair432 n m)
variable (cutF:NativeSite n)(cutC:NativeSite m)(η K a:ℝ)
variable (readX readF:Link n→List Read)(readC:Link m→List Read)
variable (z:ℂ)(lo hi:ℝ)
variable (keep:Finset (ActualOldNativePhysicalContourRootKey432
  (actualOldNativeFirstRootContourFamily432 L hL hn p cutF cutC η K a readX readF readC z)))
def actualOldNativeFirstPhysicalPostScalarRegTokens432
    (reg:ActualClosedScalarKey
      (actualOldNativeFirstPhysicalContourFiniteBank432 L hL hn p cutF cutC η K a readX readF readC z lo hi keep)→
      List (ActualOldPhysicalRead432 n m)):=
  actualOldNativePhysicalPostScalarRegTokens432
    (actualOldNativeFirstRootContourFamily432 L hL hn p cutF cutC η K a readX readF readC z)
    (actualOldNativeFirstRootContourFlat432 L hL hn cutF cutC η K a readX readF readC)
    (actualOldNativeFirstRootContourFlatMatch432 L hL hn p cutF cutC η K a readX readF readC z)
    L lo hi keep reg

def actualOldNativeFirstPhysicalPostScalarRegRoot432
    (reg:ActualClosedScalarKey
      (actualOldNativeFirstPhysicalContourFiniteBank432 L hL hn p cutF cutC η K a readX readF readC z lo hi keep)→
      List (ActualOldPhysicalRead432 n m)):=
  actualOldNativePhysicalPostScalarRegRoot432
    (actualOldNativeFirstRootContourFamily432 L hL hn p cutF cutC η K a readX readF readC z)
    (actualOldNativeFirstRootContourFlat432 L hL hn cutF cutC η K a readX readF readC)
    (actualOldNativeFirstRootContourFlatMatch432 L hL hn p cutF cutC η K a readX readF readC z)
    L lo hi keep reg
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeFirstPhysicalPostScalarRegTokens432
#print axioms Step17Source.Occupied.Marked.actualOldNativeFirstPhysicalPostScalarRegRoot432
