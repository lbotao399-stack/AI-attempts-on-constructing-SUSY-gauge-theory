import Su2Weighted.Cut

/-! Hilbert–Schmidt norm in the original counting inner product. Restricting to site sets costs the square root of the smaller spin-color count. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace XuGap.Su2Construction.Weighted
open XuGap.Su2Construction.Fine
open XuGap.Su2Construction.Block
open ActualU1GaugeAdmissionU01 ActualU1AdjointAlgebraU01
open ActualU1WilsonFrameU01 ActualU1AdmittedPolarityU01
open ActualU1BlockShiftU01 ActualU1PolaritySpectralU01
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open OriginalMeasure OriginalMeasure.Occupied WardGram
attribute [local instance] slot_nonzero
set_option maxHeartbeats 1100000
set_option maxRecDepth 4400

variable {n l : ℕ}

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

def hilbert (A : Matrix I J ℂ) := Real.sqrt (∑ j, ∑ i, ‖A i j‖^2)

omit [DecidableEq I] [DecidableEq J] in
theorem hilbert_sq (A : Matrix I J ℂ) :
    hilbert A ^ 2 = ∑ j, ∑ i, ‖A i j‖^2 :=
  Real.sq_sqrt (by positivity)

omit [DecidableEq I] [DecidableEq J] in
theorem hilbert_conj (A : Matrix I J ℂ) : hilbert Aᴴ = hilbert A := by
  unfold hilbert
  rw [Finset.sum_comm]
  simp [Matrix.conjTranspose_apply,Complex.star_def]

omit [DecidableEq I] in
theorem column_square (A : Matrix I J ℂ) (j : J) :
    ∑ i, ‖A i j‖^2 ≤ ‖A‖^2 := by
  have hh := column_bound A (Pi.single j 1)
  rw [Matrix.mulVec_single_one] at hh
  have he : len (Pi.single j (1:ℂ)) = 1 := by
    change ‖EuclideanSpace.single j (1:ℂ)‖ = 1
    simp
  rw [he,mul_one] at hh
  rw [← show len (Aᵀ j)^2 = ∑ i, ‖A i j‖^2 from len_sq _]
  exact pow_le_pow_left₀ (len_nonneg _) hh 2

theorem right_bound (X : Finset I) (Y : Finset J) (A : Matrix I J ℂ) :
    hilbert (cut X Y A) ^ 2 ≤ (Y.card:ℝ) * ‖cut X Y A‖^2 := by
  rw [hilbert_sq,← Finset.sum_subset (Finset.subset_univ Y) (by
    intro j _ hj
    simp [cut_entry,hj])]
  simpa only [nsmul_eq_mul] using Finset.sum_le_card_nsmul Y
    (fun j => ∑ i, ‖cut X Y A i j‖^2) _ (fun j _ => column_square (cut X Y A) j)

theorem both_bound (X : Finset I) (Y : Finset J) (A : Matrix I J ℂ) :
    hilbert (cut X Y A) ≤ Real.sqrt (min (X.card:ℝ) (Y.card:ℝ)) * ‖cut X Y A‖ := by
  have hh := right_bound Y X Aᴴ
  rw [← cut_conj,hilbert_conj,Matrix.l2_opNorm_conjTranspose] at hh
  have hl := right_bound X Y A
  have hb : hilbert (cut X Y A)^2 ≤ min (X.card:ℝ) (Y.card:ℝ) * ‖cut X Y A‖^2 := by
    rcases le_total (X.card:ℝ) (Y.card:ℝ) with h|h
    · rwa [min_eq_left h]
    rwa [min_eq_right h]
  have he := Real.sqrt_le_sqrt hb
  rwa [Real.sqrt_sq (by unfold hilbert; positivity),Real.sqrt_mul (by positivity),
    Real.sqrt_sq (norm_nonneg _)] at he

theorem site_bound (X : Finset (Site n)) (Y : Finset (Site l)) (A : Matrix (Slot n) (Slot l) ℂ) :
    hilbert (cut (fibers X) (fibers Y) A) ≤
      Real.sqrt (12 * min (X.card:ℝ) (Y.card:ℝ)) * ‖cut (fibers X) (fibers Y) A‖ := by
  have hh := both_bound (fibers X) (fibers Y) A
  simp only [fiber_size,Nat.cast_mul,Nat.cast_ofNat] at hh
  rwa [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 12)]

end XuGap.Su2Construction.Weighted
end
