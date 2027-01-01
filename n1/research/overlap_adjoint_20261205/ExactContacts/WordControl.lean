import ExactContacts.SingularWord

/-!
# Homogeneous norm control with the count of unfilled pairs
-/

noncomputable section
open scoped Matrix ComplexConjugate Matrix.L2OpNorm
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open XuGap.WardGram
open Filter Topology

namespace ExactContacts.Majorana

variable {N k : ℕ} [NeZero N]

theorem normalized_word (A : Kernel N) (f : Rows N k) :
    ‖orderedWord N k A f‖ = (∏ i, len (f i)) * ‖orderedWord N k A (fun i => normalized (f i))‖ := by
  let g (i : Fin k) := normalized (f i)
  have h : (fun i => (len (f i) : ℂ) • g i) = f := funext fun i => restore (f i)
  have w := (linearWord A k).map_smul_univ (fun i => (len (f i) : ℂ)) g
  rw [h,smul_eq_mul] at w
  have a := congrArg norm w
  rw [norm_mul,norm_prod] at a
  simp only [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (len_nonneg _)] at a
  exact a

theorem word_contraction (e : Even N) {A : Kernel N} (s : Skew A) (v : ‖A‖ ≤ 1) (f : Rows N k) :
    ‖orderedWord N k A f‖ ≤ ∏ i, len (f i) := by
  rw [normalized_word]
  apply mul_le_of_le_one_right (Finset.prod_nonneg fun _ _ => len_nonneg _)
  have h := block_unit A (XuGap.WardGram.normalRows (Matrix.of f))ᵀ (XuGap.WardGram.normalRows (Matrix.of f)) v (by
    rw [energy_transpose,two_mul]
    exact add_le_add (energy_normalRows _) (energy_normalRows _))
  change ‖(border A (fun i => normalized (f i))).det‖ ≤ 1 at h
  rw [← all_ranks e s,norm_pow] at h
  nlinarith

theorem word_growth (e : Even N) {A : Kernel N} (s : Skew A) (f : Rows N k)
    {r : ℝ} (p : 0 < r) (v : ‖A‖ ≤ r) :
    ‖orderedWord N k A f‖ ≤ r^((N-k)/2) * ∏ i, len (f i) := by
  have c : ‖(r:ℂ)⁻¹ • A‖ ≤ 1 := by
    rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos p,inv_mul_le_iff₀ p,mul_one]
    exact v
  have u (z : ℂ) : Skew (z • A) := by
    intro i j
    rw [Matrix.smul_apply,Matrix.smul_apply,s i j,smul_neg]
  have a := word_contraction e (u _) c f
  rw [word_degree,norm_mul,norm_pow,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos p,
    inv_pow,inv_mul_le_iff₀ (by positivity)] at a
  exact a

end ExactContacts.Majorana
