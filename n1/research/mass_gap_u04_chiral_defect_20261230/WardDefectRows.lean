import XuGap.WardDefectCompare
import XuGap.WardGramSolve
import XuGap.WardGramFilter

/-!
# Row length price and the exact singular power
-/

noncomputable section
open scoped Matrix Matrix.L2OpNorm BigOperators
open XuGap.WardGram
namespace XuGap.WardDefect

variable {N k : ℕ} [NeZero N] (A M D Q : Matrix (Fin N) (Fin N) ℂ)
    (X : Matrix (Fin k) (Fin N) ℂ)

theorem square_bound (hd : IsUnit D) (h : Dominated A D)
    (B : Matrix (Fin N) (Fin N) ℂ) {r : ℝ} (hr : 0 ≤ r) (hb : small B)
    (he : A * D⁻¹ = M * D⁻¹ + (r:ℂ) • B)
    {C : ℝ} (hc : ‖Q * D⁻¹‖ ≤ C) {z : ℂ} (hz : z^2 = (pad A (X*Q) X).det) :
    ‖z‖ ≤ Real.sqrt ‖D.det‖ * (∏ i, Real.sqrt C * len (X i)) *
      Real.sqrt (r ^ missing (pad M (X*Q) X)) := by
  have ht := relative A M D (X*Q) X hd h B hr hb he
  rw [← hz,norm_pow,Matrix.mul_assoc X] at ht
  have hh : 0 ≤ C := (norm_nonneg _).trans hc
  have hn := Finset.prod_nonneg (s := Finset.univ)
    (fun i _ => mul_nonneg (Real.sqrt_nonneg C) (len_nonneg (X i)))
  apply le_of_sq_le_sq _
    (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hn) (Real.sqrt_nonneg _))
  rw [mul_pow,Real.sq_sqrt (pow_nonneg hr _),mul_pow,Real.sq_sqrt (norm_nonneg _),
    ← Finset.prod_pow]
  apply ht.trans
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg hr _)
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  refine Finset.prod_le_prod (fun i _ => mul_nonneg (len_nonneg _) (len_nonneg _)) ?_
  intro i _
  rw [mul_pow,Real.sq_sqrt hh,Matrix.mul_apply_eq_vecMul]
  have hu := (len_mul (Q * D⁻¹) (X i)).trans
    (mul_le_mul_of_nonneg_right hc (len_nonneg _))
  exact (mul_le_mul_of_nonneg_left hu (len_nonneg _)).trans_eq (by ring)

theorem clipped_bound (V : Matrix (Fin N) (Fin N) ℂ) {m : ℝ} (hm : 0 ≤ m)
    (hv : ‖V‖ ≤ 1) (h : A = M + (m:ℂ) • V)
    {t : ℝ} (ht : 0 < t) {c : ℝ} (hc : ‖Q‖ ≤ c)
    {z : ℂ} (hz : z^2 = (pad A (X*Q) X).det) :
    ‖z‖ ≤ peak A t * (∏ i, Real.sqrt (c*t⁻¹) * len (X i)) *
      Real.sqrt ((m/t) ^ missing (pad M (X*Q) X)) := by
  let D := clip A t
  let B := (t:ℂ) • (V * D⁻¹)
  have hu : ‖D⁻¹‖ ≤ t⁻¹ := clip_cost _ ht
  have hb : ‖B‖ ≤ 1 := by
    rw [show B = (t:ℂ) • (V * D⁻¹) from rfl,norm_smul,
      Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht]
    have hi := (norm_mul_le V D⁻¹).trans (mul_le_mul hv hu (norm_nonneg _) zero_le_one)
    apply (mul_le_mul_of_nonneg_left hi ht.le).trans
    rw [one_mul,mul_inv_cancel₀ ht.ne']
  have he : A * D⁻¹ = M * D⁻¹ + ((m/t:ℝ):ℂ) • B := by
    have hf : ((m/t:ℝ):ℂ) * (t:ℂ) = m := by
      rw [← Complex.ofReal_mul,div_mul_cancel₀ _ ht.ne']
    unfold B
    rw [smul_smul,hf,← Matrix.smul_mul,← Matrix.add_mul,← h]
  have hh : ‖Q * D⁻¹‖ ≤ c*t⁻¹ :=
    (norm_mul_le _ _).trans (mul_le_mul hc hu (norm_nonneg _) ((norm_nonneg _).trans hc))
  have hp := square_bound A M D Q X (clip_unit _ ht) (clip_dominates _ _) B
    (div_nonneg hm ht.le) (fun T => energy_contract _ _ hb) he hh hz
  unfold D at hp
  rw [clip_volume A ht] at hp
  exact hp

#print axioms XuGap.WardDefect.square_bound
#print axioms XuGap.WardDefect.clipped_bound

end XuGap.WardDefect
