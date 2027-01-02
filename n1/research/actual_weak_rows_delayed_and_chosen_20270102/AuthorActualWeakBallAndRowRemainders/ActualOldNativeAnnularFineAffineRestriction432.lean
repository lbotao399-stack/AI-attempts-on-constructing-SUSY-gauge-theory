import ActualOldNativeAnnularPhysicalColumnSupport432
import ActualOldNativeAnnularPrimaryInSecondaryReads432
import ActualOldNativeAnnularSecondaryHitRoster432
import ActualOldNativePhysicalRowReadSupport432
/-! Exact original fine signed affine scalar and secondary row
contraction are unchanged when the original fine direction is
restricted to the complete literal true physical numerical read
support. The proof uses the original one-hot DF potential and
literal cut-hit zero, not an evaluated numerical support. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualNativeGroupedPathPrice851 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualPhysicalFlatSymbolEntry851
open scoped BigOperators
noncomputable section
variable {N:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩

theorem actualOldNativeAnnularFineColumnOutsideReads432
    (U:Config N.val)(h:ActualOldNativeAffineChannel432)
    (x:Site N.val)(R:ℕ)(f:RegisteredFace N.val)(c:Fin 3)
    (hf:actualOldNativeAnnularSecondaryHit432 x f.1 R)
    (q:ActualOldDirectCol432 N)
    (hq:q.1∉actualOldNativeAnnularPhysicalReadSet432 h (actualOldNativeAnnularSecondaryReadSet432 x R)):
    actualOldNativeAffinePhysicalColumn432 U h
      (fun p=>actualNativeCurvatureJet (actualOldNativeAffineSignedField432 U h)
        f.1 (orderedFaceAxis f.2 0) (orderedFaceAxis f.2 1) p.1 p.2 c) q=0:=by
  apply actualOldNativeAnnularPhysicalColumnOutside432 U h _ _ _ q hq
  intro p hp
  apply actualOldNativeFinePhysicalReadOutside432 N _ f p c
  intro hpot
  apply hp
  have hread:p.1∈actualRouteReads f.1
      (nativeSelectedFaceRoute (orderedFaceAxis f.2 0) (orderedFaceAxis f.2 1)):=by
    simpa [actualOldOrdinaryFacePotential432,actualOldRouteStoredLinksEq432] using hpot
  exact actualOldNativeAnnularSecondaryHitFaceReads432 x f.1 R hf _ _ p.1 hread

theorem actualOldNativeAnnularFinePrimaryRestriction432
    (U:Config N.val)(h:ActualOldNativeAffineChannel432)
    (w:ActualFrameInput N.val)(R:ℕ)(f:RegisteredFace N.val)(c:Fin 3):
    let E:=actualOldNativeAnnularPhysicalReadSet432 h (actualOldNativeAnnularSecondaryReadSet432 f.1 R)
    let L:=fun q:ActualOldDirectCol432 N=>actualOldNativeAffinePhysicalColumn432 U h
      (fun p=>actualNativeCurvatureJet (actualOldNativeAffineSignedField432 U h)
        f.1 (orderedFaceAxis f.2 0) (orderedFaceAxis f.2 1) p.1 p.2 c) q
    (∑q:ActualOldDirectCol432 N,actualOldNativeMarkReadRestriction432 E w q*L q)=
      ∑q:ActualOldDirectCol432 N,w q*L q:=by
  intro E L
  apply actualOldNativeAnnularAffineDirectionRestriction432
  intro q hq
  apply actualOldNativeAnnularPhysicalColumnOutside432 U h _ _ _ q hq
  intro p hp
  apply actualOldNativeFinePhysicalReadOutside432 N _ f p c
  intro hpot
  apply hp
  have hread:p.1∈actualRouteReads f.1
      (nativeSelectedFaceRoute (orderedFaceAxis f.2 0) (orderedFaceAxis f.2 1)):=by
    simpa [actualOldOrdinaryFacePotential432,actualOldRouteStoredLinksEq432] using hpot
  exact actualOldNativeAnnularPrimaryInSecondaryReads432 f.1 R _ _ p.1 hread

theorem actualOldNativeAnnularFineSecondaryRestriction432
    (T:FlatSymbol HistTwo HistTwo)(U:Config N.val)(h:ActualOldNativeAffineChannel432)
    (w:ActualFrameInput N.val)(R:ℕ)(f:RegisteredFace N.val)(c:Fin 3):
    let E:=actualOldNativeAnnularPhysicalReadSet432 h (actualOldNativeAnnularSecondaryReadSet432 f.1 R)
    let Uh:=actualOldNativeAffineSignedField432 U h
    let L:=fun q:ActualOldDirectCol432 N=>∑j:RegisteredFace N.val×Fin 3,
      actualCanonicalGaugeCoefficient T Uh R f.1 j.1.1 f.2 j.1.2 c j.2*
      actualOldNativeAffinePhysicalColumn432 U h
        (fun p=>actualNativeCurvatureJet Uh j.1.1 (orderedFaceAxis j.1.2 0)
          (orderedFaceAxis j.1.2 1) p.1 p.2 j.2) q
    (∑q:ActualOldDirectCol432 N,actualOldNativeMarkReadRestriction432 E w q*L q)=
      ∑q:ActualOldDirectCol432 N,w q*L q:=by
  intro E Uh L
  apply actualOldNativeAnnularAffineDirectionRestriction432
  intro q hq
  unfold L
  apply Finset.sum_eq_zero
  intro j _
  by_cases hj:actualOldNativeAnnularSecondaryHit432 f.1 j.1.1 R
  · rw [actualOldNativeAnnularFineColumnOutsideReads432 U h f.1 R j.1 j.2 hj q hq,mul_zero]
  · rw [actualOldNativeAnnularSecondaryOutsideHitZero432 T Uh R f.1 j.1.1 f.2 j.1.2 c j.2 hj,zero_mul]
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeAnnularFineColumnOutsideReads432
#print axioms Step17Source.Occupied.Marked.actualOldNativeAnnularFinePrimaryRestriction432
#print axioms Step17Source.Occupied.Marked.actualOldNativeAnnularFineSecondaryRestriction432
