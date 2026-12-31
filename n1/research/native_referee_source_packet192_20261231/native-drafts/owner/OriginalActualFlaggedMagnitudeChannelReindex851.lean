import OriginalActualInnerUnionMagnitude851
import OriginalActualRepairPathCompatibility851

/-! Exact physical cross-channel flagged-output chord bank. A signed
coordinate reindex is not equality of raw records: the group element
at each paired oriented face is the actual conjugate or conjugate
inverse under the genuine chart frame. Once-per-face sum is invariant.
Source-only. -/
namespace XuGap.ActualFlaggedMagnitudeChannelReindex851
open ActualPhysicalRowPriceBinding851 ActualNativeCurvatureChord851
 ActualOwnerEnergyBinding851 ActualInnerUnionMagnitude851 ActualRepairPathCompatibility851
open scoped BigOperators
noncomputable section
variable {Y F B C K:Type}[Fintype F][Fintype B][Fintype C][Fintype K][DecidableEq C]
 {n m:ℕ}[NeZero n][NeZero m]
variable (X X':Input (n:=n) (m:=m) (F:=F) (B:=B) (C:=C) (K:=K))

theorem actualOwnedFlaggedMagnitudeReindex
    (own:Y→Bool)(coarse coarse':C→Y)(e:C≃C)
    (htc:X'.tc=X.tc)
    (hown:∀q,own (coarse' (e q))=own (coarse q))
    (hgroup:∀q,∃ a,
      X'.coarseGroup (e q)=a*X.coarseGroup q*a⁻¹ ∨
      X'.coarseGroup (e q)=a*(X.coarseGroup q)⁻¹*a⁻¹):
    ownedFlaggedMagnitude X' own coarse'=ownedFlaggedMagnitude X own coarse:=by
  classical
  have hh:∀q,chord (X'.coarseGroup (e q))=chord (X.coarseGroup q):=by
    intro q
    obtain ⟨a,ha|ha⟩:=hgroup q
    · rw [ha,chordConj]
    · rw [ha,chordConj,chordInv]
  rw [ownedFlaggedMagnitudeUniv X',ownedFlaggedMagnitudeUniv X]
  rw [← e.sum_comp (fun q=>if own (coarse' q) then
      (if X'.tc<chord (X'.coarseGroup q) then chord (X'.coarseGroup q) else 0) else 0)]
  apply Finset.sum_congr rfl
  intro q _
  rw [hown q,hh q,htc]

end
end XuGap.ActualFlaggedMagnitudeChannelReindex851
#print axioms XuGap.ActualFlaggedMagnitudeChannelReindex851.actualOwnedFlaggedMagnitudeReindex
