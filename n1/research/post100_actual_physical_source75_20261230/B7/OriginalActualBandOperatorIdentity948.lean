import OriginalActualBandBinomialIdentity948
import OriginalActualCountableBandPath948
import Mathlib.Analysis.Matrix
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Normed

set_option maxRecDepth 8000
set_option maxHeartbeats 600000
open scoped Matrix BigOperators NNReal
namespace OriginalActualCompletePathMatrix948
noncomputable section

theorem choose_neg_one (k : ℕ) : Ring.choose (-1:ℂ) k=(-1:ℂ)^k := by
  induction k with
  | zero => simp [Ring.choose_zero_right]
  | succ k ih =>
    have h := Ring.choose_smul_choose (-1:ℂ) (n:=k+1) (k:=k) (Nat.le_succ k)
    rw [Nat.choose_succ_self_right,Nat.add_sub_cancel_left,Ring.choose_one_right,
      nsmul_eq_mul,Nat.cast_succ,ih] at h
    have hn : ((k:ℂ)+1)≠0 := by
      exact_mod_cast (by positivity : (0:ℝ)<(k:ℝ)+1).ne'
    rw [pow_succ]
    apply mul_left_cancel₀ hn
    linear_combination h

theorem bandPS_squared_coeff (k : ℕ) :
    PowerSeries.coeff ℂ k (bandPS*bandPS)=(-1:ℂ)^k := by
  rw [bandPS_eq,← PowerSeries.binomialSeries_add,
    show (-1/2:ℂ)+(-1/2) = -1 by ring,PowerSeries.binomialSeries_coeff]
  simpa using choose_neg_one k

variable {n : Type} [Fintype n] [DecidableEq n] [Nonempty n]
local instance : NormedRing (Matrix n n ℂ) := Matrix.linftyOpNormedRing
local instance : NormedAlgebra ℂ (Matrix n n ℂ) := Matrix.linftyOpNormedAlgebra

omit [Fintype n] [DecidableEq n] [Nonempty n] in
/-- Signed numeric entry is controlled by genuine complete path price
because each original exponential path weight is at least one. -/
theorem norm_signed_entry_le (A : PathMatrix n n) (hw : WeightsGEOne A) (i j : n) :
    ‖signed A i j‖ ≤ absPrice A i j := by
  letI := A.finite i j
  unfold signed absPrice
  apply (norm_sum_le _ _).trans
  exact Finset.sum_le_sum (fun p _ => le_mul_of_one_le_right (norm_nonneg _) (hw i j p))

omit [Nonempty n] in
theorem norm_signed_le_pathRow (A : PathMatrix n n) (r : ℝ) (hr : 0≤r)
    (hw : WeightsGEOne A) (hA : PathRow A r) :
    ‖signed A‖≤r := by
  rw [Matrix.linfty_opNorm_def]
  let b : ℝ≥0 := ⟨r,hr⟩
  change ↑((Finset.univ : Finset n).sup fun i => ∑ j, ‖signed A i j‖₊) ≤ (b:ℝ)
  apply NNReal.coe_le_coe.mpr
  apply Finset.sup_le
  intro i _
  apply NNReal.coe_le_coe.mp
  push_cast
  exact (Finset.sum_le_sum (fun j _ => norm_signed_entry_le A hw i j)).trans (hA i)

def bandOperator (E : Matrix n n ℂ) : Matrix n n ℂ :=
  ∑' k, bandCoeff k • E^k

theorem band_norm_summable (E : Matrix n n ℂ) (he : ‖E‖<1) :
    Summable (fun k => ‖bandCoeff k • E^k‖) := by
  apply Summable.of_norm_bounded (fun k => ‖E‖^k)
    (summable_geometric_of_lt_one (norm_nonneg _) he)
  intro k
  rw [Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),norm_smul]
  calc
    _ ≤ 1*‖E^k‖ := mul_le_mul_of_nonneg_right (bandCoeff_norm_le k) (norm_nonneg _)
    _ ≤ _ := by rw [one_mul];exact norm_pow_le _ _

/-- Exact analytic inverse-square-root identity for the COUNTABLE
native Band source on its real small defect. Cauchy product uses
absolute summability, no spectral invertibility postulate. -/
theorem bandOperator_square (E : Matrix n n ℂ) (he : ‖E‖<1) :
    bandOperator E*bandOperator E=∑' k : ℕ, (-E)^k := by
  unfold bandOperator
  rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm
    (band_norm_summable E he) (band_norm_summable E he)]
  apply tsum_congr
  intro k
  have hk := bandPS_squared_coeff k
  have heq : (∑ p ∈ Finset.antidiagonal k, bandCoeff p.1 * bandCoeff p.2)=(-1:ℂ)^k := by
    simpa [PowerSeries.coeff_mul,bandPS] using hk
  calc
    _ = ∑ p ∈ Finset.antidiagonal k, (bandCoeff p.1 * bandCoeff p.2) • E^k := by
      apply Finset.sum_congr rfl
      intro p hp
      rw [smul_mul_smul_comm,← pow_add,Finset.mem_antidiagonal.mp hp]
    _ = (-1:ℂ)^k • E^k := by rw [← Finset.sum_smul, heq]
    _ = _ := by rw [← smul_pow,neg_one_smul]

theorem bandOperator_inverse_square (E : Matrix n n ℂ) (he : ‖E‖<1) :
    (1+E)*(bandOperator E*bandOperator E)=1 := by
  rw [bandOperator_square E he,← sub_neg_eq_add]
  exact mul_neg_geom_series (-E) (by rwa [norm_neg])

/-- Every signed powers multiplier commutes with the same native W
whose own defect is W²−1, so no separate block projection. -/
theorem bandOperator_commute (W E : Matrix n n ℂ) (h : Commute W E) (he : ‖E‖<1) :
    Commute W (bandOperator E) := by
  have hs := (band_norm_summable E he).of_norm
  unfold bandOperator Commute SemiconjBy
  rw [← hs.tsum_mul_left,← hs.tsum_mul_right]
  apply tsum_congr
  intro k
  rw [Matrix.mul_smul,Matrix.smul_mul]
  exact congrArg (fun z : Matrix n n ℂ => bandCoeff k • z) (h.pow_right k).eq

/-- The actual unmasked signed band operator is an involution once
E=W²−1 and the actual complete grouped E cap supplies ‖E‖<1. -/
theorem bandSign_involution (W : Matrix n n ℂ) (he : ‖W^2-1‖<1) :
    (W*bandOperator (W^2-1))*(W*bandOperator (W^2-1))=1 := by
  have hc : Commute W (W^2-1) := by
    unfold Commute SemiconjBy
    noncomm_ring
  have h := (bandOperator_commute W (W^2-1) hc he).eq
  calc
    _ = W*(bandOperator (W^2-1)*W)*bandOperator (W^2-1) := by noncomm_ring
    _ = W*(W*bandOperator (W^2-1))*bandOperator (W^2-1) := by rw [← h]
    _ = W^2*(bandOperator (W^2-1)*bandOperator (W^2-1)) := by rw [pow_two]; noncomm_ring
    _ = (1+(W^2-1))*(bandOperator (W^2-1)*bandOperator (W^2-1)) := by
      rw [add_comm,sub_add_cancel]
    _ = 1 := bandOperator_inverse_square _ he

end
end OriginalActualCompletePathMatrix948
#print axioms OriginalActualCompletePathMatrix948.choose_neg_one
#print axioms OriginalActualCompletePathMatrix948.norm_signed_le_pathRow
#print axioms OriginalActualCompletePathMatrix948.bandOperator_square
#print axioms OriginalActualCompletePathMatrix948.bandOperator_inverse_square
#print axioms OriginalActualCompletePathMatrix948.bandSign_involution
