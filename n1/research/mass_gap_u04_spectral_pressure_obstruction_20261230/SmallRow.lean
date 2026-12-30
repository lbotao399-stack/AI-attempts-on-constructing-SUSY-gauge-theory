import SoftRank.Direction

/-! There is a strict candidate on every admitted configuration with one sufficiently small mode. -/
noncomputable section
namespace SoftRank
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Matrix Finset
open scoped ComplexOrder
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU2GWAlgebra
open XuGap.ActualD01SpectralProjection XuGap.ActualD01NativeInverse
open XuGap.ActualU1PolaritySpectralU01
variable {n : ℕ} [NeZero n] {β m t b : ℝ} {p r : ℕ}
  {U : Config n} {keep : ℝ → Bool}
variable {R : ℝ} {k : ℕ}
open XuGap.OriginalMeasure XuGap.WardGram
variable {s D L : ℝ}
open MeasureTheory
variable {V : Set (Config n)} {c : ℝ}
open XuGap.ActualU1AdmittedPolarityU01 XuGap.ActualU1SourceWellDefinedU01
open XuGap.ActualU1GaugeContinuityU01
open Filter Topology
variable {u a : ℝ} {ξ : Slot n → ℂ}

theorem energy_column (ha : gaugeDensity β U ≠ 0) (m : ℝ) (i : Slot n) :
    len ((fun j => energyFrame U j i) ᵥ* majoranaMatrix U m) ^ 2 =
      raised m (energyEigen U i) := by
  have e := row_length (majoranaMatrix U m * energyFrame U) i
  rw [in_frame ha,diagonal_apply_eq] at e
  rw [← Matrix.mulVec_transpose,unorder_skew ha,neg_mulVec,
    show ∀ x : Slot n → ℂ, len (-x) = len x from fun x => by simp [len]]
  exact Complex.ofReal_injective e.symm

omit [NeZero n] in
theorem valid_if (hu : 0 < u) (hn : len ξ = 1) (M : Op n)
    (hs : len (ξ ᵥ* M) ≤ u) : possible M u := by
  refine ⟨(((3/4:ℝ):ℂ) • ξ),?_⟩
  rw [merit,len_smul,Matrix.vecMul_smul,len_smul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (by norm_num : (0:ℝ) < 3/4),hn,lt_min_iff,lt_min_iff]
  exact ⟨⟨by norm_num,by norm_num⟩,by linarith⟩

theorem can_read (ha : gaugeDensity β U ≠ 0) (hu : 0 < u) (hh : m^2+b^2 ≤ u^2)
    (hd : ∀ d, keep d → d ≤ b^2) (hk : 0 < (energyMask U keep).rank) :
    possible (majoranaExtension U m) u := by
  obtain ⟨i,hi⟩ := card_pos.mp (hk.trans_le (energy_rank U keep))
  have h := raised_bound (m:=m) (energy_eigen_nonnegative U i) (hd _ (mem_filter.mp hi).2)
  rw [majoranaExtension_eq_actual β _ _ (actual_slack_admitted β _ ha)]
  apply valid_if hu (unit_column U i)
  apply le_of_sq_le_sq _ hu.le
  rw [energy_column ha]
  exact h.trans hh

#print axioms SoftRank.energy_column
#print axioms SoftRank.valid_if
#print axioms SoftRank.can_read

end SoftRank
end
