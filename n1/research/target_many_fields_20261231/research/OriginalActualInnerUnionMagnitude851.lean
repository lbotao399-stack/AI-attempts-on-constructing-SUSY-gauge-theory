import OriginalActualOwnerAllFlaggedMagnitude851
import OriginalActualInnerUnionReserve851

/-! Exact original full owner H2 union of its actual disjoint inner
components, now retaining the sum of distinct actual flagged physical
coarse face chords as well as the chosen seed inventory. No independent
owner norm, no duplication by incident output flag sites. Source-only. -/
namespace XuGap.ActualInnerUnionMagnitude851
open NativeSchwartz ActualInnerOwnerRefinement851 ActualSeedOwnerCardinality851
 ActualOwnerEnergyBinding851 ActualInnerUnionReserve851 ActualPhysicalRowPriceBinding851
 ActualNativeCurvatureChord851 ActualOwnerAllFlaggedMagnitude851
open scoped BigOperators
noncomputable section
variable {Y Seed F B C K:Type}[PseudoMetricSpace Y][Fintype Y][Fintype Seed]
 [Fintype F][Fintype B][Fintype C][Fintype K][DecidableEq F][DecidableEq B][DecidableEq C]
 {n m:ℕ}[NeZero n][NeZero m]
variable (X:Input (n:=n) (m:=m) (F:=F) (B:=B) (C:=C) (K:=K))

def ownedFlaggedMagnitude (own:Y→Bool)(coarse:C→Y):ℝ:=
  flaggedMagnitude X (rawOwned own coarse)

theorem ownedFlaggedMagnitudeUniv (own:Y→Bool)(coarse:C→Y):
    ownedFlaggedMagnitude X own coarse=
      ∑ q:C,if own (coarse q) then
        (if X.tc<chord (X.coarseGroup q) then chord (X.coarseGroup q) else 0) else 0:=by
  classical
  unfold ownedFlaggedMagnitude flaggedMagnitude flaggedOutputSet rawOwned
  simp only [Finset.filter_filter,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro q _
  cases h:own (coarse q) <;> simp [h]

theorem actualInnerMagnitudePartition (sites:Seed→Finset Y)(r:ℝ)(hr:0≤r)
    (C0:originalFullSeedComponent851 sites r)(coarse:C→Y):
    ownedFlaggedMagnitude X (actualInnerUnionMask sites r C0) coarse=
      ∑ A∈actualInnerOwnersOfFull sites r C0,
        ownedFlaggedMagnitude X (actualInnerMask sites r A) coarse:=by
  simp only [ownedFlaggedMagnitudeUniv X]
  exact actualInnerMaskSum sites r hr C0 coarse
    (fun q=>if X.tc<chord (X.coarseGroup q) then chord (X.coarseGroup q) else 0)

/-- The exact physical channel raw supplier for E before annular loss.
Each hLocal is the preceding actualLocalOwnerRawMagnitude at its own
literal H2 anchors and actual chosen seed count (a subset of native
physical threshold count), with the unchanged physical rows X.eval. -/
theorem actualFullInnerRawReserveMagnitude (sites:Seed→Finset Y)(r:ℝ)(hr:0≤r)
    (C0:originalFullSeedComponent851 sites r)
    (fine:F→Y)(noise:B→Y)(coarse:C→Y)(compl:K→Y)(c μ:ℝ)
    (hLocal:∀ A∈actualInnerOwnersOfFull sites r C0,
      c*X.t^2*((actualInnerSeeds sites r A).card:ℝ)+
        μ*X.t*ownedFlaggedMagnitude X (actualInnerMask sites r A) coarse≤
        rawOwnedEnergy (actualInnerMask sites r A) fine noise coarse compl X.eval):
    c*X.t^2*(nativeOwnerCount sites r C0:ℝ)+
      μ*X.t*ownedFlaggedMagnitude X (actualInnerUnionMask sites r C0) coarse≤
      rawOwnedEnergy (actualInnerUnionMask sites r C0) fine noise coarse compl X.eval:=by
  classical
  rw [actualInnerRawPartition sites r hr C0 fine noise coarse compl X.eval]
  have hc:(∑ A∈actualInnerOwnersOfFull sites r C0,((actualInnerSeeds sites r A).card:ℝ))=
      (nativeOwnerCount sites r C0:ℝ):=by exact_mod_cast actualInnerCountPartition sites r hr C0
  rw [←hc,actualInnerMagnitudePartition X sites r hr C0 coarse,Finset.mul_sum,Finset.mul_sum,
    ←Finset.sum_add_distrib]
  exact Finset.sum_le_sum hLocal

end
end XuGap.ActualInnerUnionMagnitude851
#print axioms XuGap.ActualInnerUnionMagnitude851.actualInnerMagnitudePartition
#print axioms XuGap.ActualInnerUnionMagnitude851.actualFullInnerRawReserveMagnitude
