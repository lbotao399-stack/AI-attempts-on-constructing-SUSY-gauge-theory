import SeaFour.Draw

/-! The sole missing pair of heights for the size argument is a repeated rank-two kernel. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaFour

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01 ActualU2GWAlgebra
open SeaSpectator SeaRecords SeaFrames SeaFloor
open ActualU2GaugeMass ActualD01SpectralCharge ActualU2SpinReality ActualU2AdmittedSkew
open SeaHopping
open SeaTranslations
open SeaFilter
open SeaWidths SeaGeometry
open SeaZero
open SeaRatio
open SeaMoment
open SeaLocal
open SeaIsotropy
open SeaChiral
open SeaMeasured
variable {n : ℕ} [NeZero n] {U : Config n} {β x y c d t : ℝ}
variable (a : gaugeDensity β U ≠ 0) (hc : c ∈ spectrumRows U) (hd : d ∈ spectrumRows U)
include a hc in
theorem diagonal (ok : Available U c c) : ∃ S, Withdraw U c c S := by
  rcases (height_unit (show Active β U 1 from ⟨a,one_pos,le_rfl⟩) hc).eq_or_lt with p|p
  · subst c
    refine ⟨∅,fun m => ?_⟩
    rw [Finset.prod_empty,cost_eq]
    simp [level]
  have h : 4 ≤ copies U c := by
    rcases (height_nonneg hc).eq_or_lt with l|l
    · subst c; exact ok rfl rfl
    exact Nat.le_of_dvd (lt_of_lt_of_le (by decide) (low_copies a hc p)) (interior_copies a l p)
  obtain ⟨S,_,v⟩ := selections h
  refine ⟨S, fun m => ?_⟩
  rw [v]
  ring

include a hc hd in
theorem distinct_heights (ne : c ≠ d) : ∃ S, Withdraw U c d S := by
  obtain ⟨S,u,p⟩ := take_two a hc
  obtain ⟨T,v,q⟩ := take_two a hd
  have x : Disjoint S T := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    have e := (u i hi).symm.trans (v i hj)
    exact ne (le_antisymm
      (le_of_sq_le_sq e.le (height_nonneg hd)) (le_of_sq_le_sq e.ge (height_nonneg hc)))
  exact ⟨S ∪ T, fun m => by rw [Finset.prod_union x,p,q]⟩

include a hc hd in
theorem withdrawable (ok : Available U c d) : ∃ S, Withdraw U c d S := by
  by_cases e : c = d
  · subst d; exact diagonal a hc ok
  exact distinct_heights a hc hd e

include a hc in
theorem missing (bad : ¬ Available U c d) : c = 0 ∧ d = 0 ∧ copies U 0 = 2 := by
  unfold Available at bad
  push_neg at bad
  obtain ⟨rfl,rfl,l⟩ := bad
  have s := low_copies a hc zero_lt_one
  have z := native_even a
  exact ⟨rfl,rfl,by omega⟩

#print axioms XuGap.SeaFour.diagonal
#print axioms XuGap.SeaFour.distinct_heights
#print axioms XuGap.SeaFour.withdrawable
#print axioms XuGap.SeaFour.missing

end XuGap.SeaFour
