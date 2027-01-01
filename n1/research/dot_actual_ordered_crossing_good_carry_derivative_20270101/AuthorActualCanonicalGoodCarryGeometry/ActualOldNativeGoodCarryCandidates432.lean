import ActualOldRegisteredOrdinaryInputCoreUnified432
/-! Complete literal geometric carry candidate set of the actual old
registered M_f/M_n rows. It depends only on the same cut and actual
physical lift/path endpoint registration, never on a possibly zero
numerical entry or the external coarse field. This is the exact set
for the good-side pull; all omitted original M entries vanish. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualPhysicalFlatSymbolEntry851
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualSixPhysicalRows851
  XuGap.ActualPhysicalRowPriceBinding851
open scoped Matrix BigOperators
variable {n m:ℕ}[NeZero n][NeZero m]
local notation "F" => RegisteredFace n
local notation "B" => RegisteredBond m
local notation "C" => RegisteredFace m
local notation "K" => RegisteredComplement m

def actualOldNativeGoodCarryCandidates432(step:ActualOrdinaryHistoryStep)(R:ℕ)
    (a:InputRow F B):Finset (CC C):=by
  classical
  exact Finset.univ.filter (fun b=>match a with
    | .inl f=>∃u:Fin 4→Fin (2*R+1),
      let z:=boundedLiftVector R u
      let r:=actualCenteredMidResidue step.L (registeredResidue step.L step.hL f.1.1)
      registeredCellHit (nativeCenteredParent step.L f.1.1) z b.1.1 ∧
        (canonicalRoute (registeredMixedDisplacement step.L r z)).length≤R
    | .inr q=>∃u:Fin 4→Fin (2*(R/step.L)+1),
      let z:=boundedLiftVector (R/step.L) u
      (canonicalRoute z).length≤R/step.L ∧ endSigned q.1.1 (canonicalRoute z)=b.1.1)

theorem actualOldNativeGoodCarryCandidateZero432
    (S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)
    (row:ActualOrdinaryRowConstants)(v:ActualPhysicalRowScalars)
    (U Ubar:Config n)(W:Config m)(Q:RegisteredBond m→SU2)(R:ℕ)
    (a:InputRow F B)(b:CC C)
    (hb:b∉actualOldNativeGoodCarryCandidates432 step R a):
    (registeredOrdinaryInput S step row v U Ubar W Q R).M a b=0:=by
  classical
  rcases a with f|q
  · have hnone:¬∃u:Fin 4→Fin (2*R+1),
      let z:=boundedLiftVector R u
      let r:=actualCenteredMidResidue step.L (registeredResidue step.L step.hL f.1.1)
      registeredCellHit (nativeCenteredParent step.L f.1.1) z b.1.1 ∧
        (canonicalRoute (registeredMixedDisplacement step.L r z)).length≤R:=by
      simpa [actualOldNativeGoodCarryCandidates432] using hb
    change registeredOrdinaryMf S step row Ubar R f.1.1 b.1.1
      (registeredDoubledFace f.1.2 f.2.1) (registeredDoubledFace b.1.2 b.2.1) f.2.2 b.2.2=0
    unfold registeredOrdinaryMf actualOrdinaryMfPhysicalPath actualPrescribedGaugePathCoefficient
    apply Finset.sum_eq_zero
    intro u _
    dsimp only
    split
    · rename_i hh
      have hnot:¬(canonicalRoute (registeredMixedDisplacement step.L
        (actualCenteredMidResidue step.L (registeredResidue step.L step.hL f.1.1))
        (boundedLiftVector R u))).length≤R:=fun hp=>hnone ⟨u,hh,hp⟩
      rw [if_neg hnot]
    · rfl
  · have hnone:¬∃u:Fin 4→Fin (2*(R/step.L)+1),
      let z:=boundedLiftVector (R/step.L) u
      (canonicalRoute z).length≤R/step.L ∧ endSigned q.1.1 (canonicalRoute z)=b.1.1:=by
      simpa [actualOldNativeGoodCarryCandidates432] using hb
    change registeredMn S step row W (R/step.L) q b=0
    unfold registeredMn actualCanonicalGaugeCoefficient
    apply Finset.sum_eq_zero
    intro u _
    dsimp only
    rw [if_neg (fun hp=>hnone ⟨u,hp⟩)]

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeGoodCarryCandidateZero432
