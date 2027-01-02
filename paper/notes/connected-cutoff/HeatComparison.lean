import Mathlib.Analysis.Calculus.ContDiff.RCLike
import YM.CF.Lattice.Overlap
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Real.Sign
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace Paper.Reflection
open Real
/-- At every eigenvalue in the admissible Wilson band, in the auxiliary time convention. -/
private lemma heat_scalar {u x : ℝ} (hu : 0 ≤ u) (hx : 1/2 ≤ x^2) :
    |Real.tanh (u*x/2) - Real.sign x| ≤ 2 * Real.exp (-u * Real.sqrt (1/2)) := by
  have gap : Real.sqrt (1/2) ≤ |x| :=
    (Real.sqrt_le_iff.mpr ⟨abs_nonneg _, by rwa [sq_abs]⟩)
  have pos (y : ℝ) (hy : 0 < y) (hg : Real.sqrt (1/2) ≤ y) :
      |Real.tanh (u*y/2) - Real.sign y| ≤ 2 * Real.exp (-u * Real.sqrt (1/2)) := by
    rw [Real.sign_of_pos hy, Real.tanh_eq, div_sub_one (by positivity)]
    rw [show Real.exp (u*y/2) - Real.exp (-(u*y/2)) -
      (Real.exp (u*y/2) + Real.exp (-(u*y/2))) = -(2 * Real.exp (-(u*y/2))) by ring,
      abs_div, abs_neg, abs_of_pos (by positivity), abs_of_pos (by positivity)]
    calc
      _ ≤ 2 * Real.exp (-(u*y/2)) / Real.exp (u*y/2) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (le_add_of_nonneg_right (by positivity))
      _ = 2 * Real.exp (-u*y) := by rw [mul_div_assoc, ← Real.exp_sub]; congr 2; ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hg (neg_nonpos.mpr hu))
  rcases lt_or_gt_of_ne (show x ≠ 0 by intro h; rw [h] at hx; norm_num at hx) with h|h
  · rw [abs_of_neg h] at gap
    have k := pos (-x) (by linarith) gap
    rw [mul_neg, neg_div, Real.tanh_neg, Real.sign_of_pos (neg_pos.mpr h)] at k
    rw [Real.sign_of_neg h, show Real.tanh (u*x/2) - -1 = -(-Real.tanh (u*x/2) - 1) by ring, abs_neg]
    exact k
  · rw [abs_of_pos h] at gap
    exact pos x h gap

/-- The extensive part has no exponentially small bound. Only the displayed remainder does. -/
private lemma heat_log_scalar {u x : ℝ} (hu : 0 ≤ u) (hx : 1/2 ≤ x^2) :
    Real.log (Real.cosh (u*x/2)) - (u*|x|/2 - Real.log 2) ∈
      Set.Icc 0 (Real.exp (-u * Real.sqrt (1/2))) := by
  have gap : Real.sqrt (1/2) ≤ |x| :=
    Real.sqrt_le_iff.mpr ⟨abs_nonneg _, by rwa [sq_abs]⟩
  have e : Real.cosh (u*x/2) = Real.exp (u*|x|/2) * (1 + Real.exp (-u*|x|)) / 2 := by
    rw [show Real.cosh (u*x/2) = Real.cosh (u*|x|/2) by
      rcases le_total 0 x with h|h
      · rw [abs_of_nonneg h]
      · rw [abs_of_nonpos h, mul_neg, neg_div, Real.cosh_neg]]
    rw [Real.cosh_eq, mul_add, mul_one, ← Real.exp_add,
      show u*|x|/2 + -u*|x| = -(u*|x|/2) by ring]
  rw [e, Real.log_div (by positivity) (by norm_num), Real.log_mul (by positivity) (by positivity),
    Real.log_exp, show u*|x|/2 + Real.log (1 + Real.exp (-u*|x|)) - Real.log 2 -
      (u*|x|/2 - Real.log 2) = Real.log (1 + Real.exp (-u*|x|)) by ring]
  refine ⟨Real.log_nonneg (le_add_of_nonneg_right (by positivity)), ?_⟩
  have h := Real.log_le_sub_one_of_pos (show 0 < 1 + Real.exp (-u*|x|) by positivity)
  rw [add_sub_cancel_left] at h
  exact h.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left gap (neg_nonpos.mpr hu)))


open Matrix YM.CF
open scoped Matrix.Norms.L2Operator
attribute [local instance] YM.CF.opCStarAlgebra

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

omit [Nonempty ι] in
private lemma cfc_trace_real {A : Op ι} (ha : A.IsHermitian) (f : ℝ → ℝ) :
    (Matrix.trace (cfc f A)).re = ∑ i, f (ha.eigenvalues i) := by
  rw [ha.cfc_eq]
  change (Matrix.trace (spectral ha.eigenvectorUnitary (f ∘ ha.eigenvalues))).re = _
  rw [spectral, twist_formula, Matrix.trace_mul_cycle,
    show star ha.eigenvectorUnitary.val * ha.eigenvectorUnitary.val = 1 from
      ha.eigenvectorUnitary.property.1, one_mul, Matrix.trace_diagonal]
  simp only [Complex.re_sum, Complex.ofReal_re, Function.comp_apply]

/-- Uniform spectral bound. This uses a Wilson band only, including when the
massless overlap operator is singular. -/
theorem sign_heat_bound {A : Op ι} (hs : Safe A) {u : ℝ} (hu : 0 ≤ u) :
    ‖cfc (fun h : ℝ => Real.tanh (u*h/2)) A - cfc Real.sign A‖ ≤
      2 * Real.exp (-u * Real.sqrt (1/2)) := by
  have ha := Matrix.isHermitian_iff_isSelfAdjoint.mpr hs.self
  have he : A = spectral ha.eigenvectorUnitary ha.eigenvalues := ha.spectral_theorem
  rw [ha.cfc_eq, ha.cfc_eq]
  change ‖spectral ha.eigenvectorUnitary (fun i => Real.tanh (u * ha.eigenvalues i / 2)) -
    spectral ha.eigenvectorUnitary (Real.sign ∘ ha.eigenvalues)‖ ≤ _
  rw [spectral_sub, spectral, twist_norm, Matrix.l2_opNorm_diagonal]
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  simp only [Complex.norm_real, Real.norm_eq_abs, Pi.sub_apply, Function.comp_apply]
  exact heat_scalar hu (hs.eig_lower he i)

/-- Upper and lower estimates on the logarithm of the exact determinant
prefactor, with its extensive link-dependent trace retained. -/
theorem heat_weight_bound {A : Op ι} (hs : Safe A) {u : ℝ} (hu : 0 ≤ u) :
    (Matrix.trace (cfc (fun h : ℝ => Real.log (Real.cosh (u*h/2))) A)).re / 2 -
      (u / 4 * (Matrix.trace (cfc (fun h : ℝ => |h|) A)).re -
        Fintype.card ι / (2:ℝ) * Real.log 2) ∈
      Set.Icc 0 (Fintype.card ι / (2:ℝ) * Real.exp (-u * Real.sqrt (1/2))) := by
  have ha := Matrix.isHermitian_iff_isSelfAdjoint.mpr hs.self
  have he : A = spectral ha.eigenvectorUnitary ha.eigenvalues := ha.spectral_theorem
  let r := fun i => Real.log (Real.cosh (u * ha.eigenvalues i / 2)) -
    (u * |ha.eigenvalues i| / 2 - Real.log 2)
  have hr (i : ι) : r i ∈ Set.Icc 0 (Real.exp (-u * Real.sqrt (1/2))) :=
    heat_log_scalar hu (hs.eig_lower he i)
  have lo : 0 ≤ ∑ i, r i := Finset.sum_nonneg fun i _ => (hr i).1
  have hi : (∑ i, r i) ≤ Fintype.card ι * Real.exp (-u * Real.sqrt (1/2)) := by
    simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
      Finset.sum_le_sum (s := Finset.univ) (fun i _ => (hr i).2)
  rw [cfc_trace_real ha, cfc_trace_real ha]
  simp only [r, Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul] at lo hi
  constructor <;> linarith only [lo, hi]
section
omit [Nonempty ι]

/-- A finite marked Gaussian is a polynomial even at zero modes. This proof
puts no norm on the exterior algebra and uses no inverse of the kernel. -/
private lemma powers_smooth {G : Type*} [Ring G] [Algebra ℂ G] (C : Op ι)
    (v : ι → ι → G) (k : ℕ) (L : G →ₗ[ℂ] ℂ) :
    ContDiff ℝ 1 fun A : Op ι =>
      L (((1/2 : ℂ) • ∑ i, ∑ j, (C * A) i j • v i j) ^ k) := by
  induction k generalizing L with
  | zero => simp only [pow_zero]; exact contDiff_const
  | succ k ih =>
    simp only [pow_succ', smul_mul_assoc, Finset.sum_mul, map_smul, map_sum, smul_eq_mul]
    refine contDiff_const.mul (ContDiff.sum fun i _ => ContDiff.sum fun j _ => ?_)
    let E : Op ι →ₗ[ℝ] ℂ :=
      { toFun := fun A => (C * A) i j
        map_add' := fun A B => by rw [mul_add, Matrix.add_apply]
        map_smul' := fun r A => by simp }
    exact E.toContinuousLinearMap.contDiff.mul (ih (L.comp (LinearMap.mulLeft ℂ (v i j))))

/-- A compact operator ball gives a common marked modulus for every admissible
gauge background at this cutoff. The constant may depend on the insertion,
matrix size, and radius. -/
theorem marked_lipschitz {G : Type*} [Ring G] [Algebra ℂ G] (C : Op ι)
    (v : ι → ι → G) (L : G →ₗ[ℂ] ℂ) (R : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ A B : Op ι, ‖A‖ ≤ R → ‖B‖ ≤ R →
      ‖L (∑ k ∈ Finset.range (Fintype.card ι + 1), (k.factorial : ℂ)⁻¹ •
        ((1/2 : ℂ) • ∑ i, ∑ j, (C * A) i j • v i j) ^ k) -
        L (∑ k ∈ Finset.range (Fintype.card ι + 1), (k.factorial : ℂ)⁻¹ •
        ((1/2 : ℂ) • ∑ i, ∑ j, (C * B) i j • v i j) ^ k)‖ ≤ K * ‖A - B‖ := by
  let f := fun A : Op ι => L (∑ k ∈ Finset.range (Fintype.card ι + 1), (k.factorial : ℂ)⁻¹ •
      ((1/2 : ℂ) • ∑ i, ∑ j, (C * A) i j • v i j) ^ k)
  have hf : ContDiff ℝ 1 f := by
    simp only [f, map_sum, map_smul, smul_eq_mul]
    exact ContDiff.sum fun k _ => contDiff_const.mul (powers_smooth C v k L)
  obtain ⟨K, hK⟩ := hf.contDiffOn.exists_lipschitzOnWith one_ne_zero
    (convex_closedBall (0 : Op ι) R) (isCompact_closedBall _ _)
  refine ⟨K, K.coe_nonneg, fun A B hA hB => ?_⟩
  simpa only [dist_eq_norm, f] using hK.dist_le_mul A (mem_closedBall_zero_iff.mpr hA) B (mem_closedBall_zero_iff.mpr hB)
end

/-- The additive mass and the finite heat time are separated. The first
summand is measured in the auxiliary additive mass convention. -/
theorem heat_kernel_bound {A : Op ι} (hs : Safe A) (g : Op ι) (hg : ‖g‖ = 1)
    {u : ℝ} (hu : 0 ≤ u) (m : ℝ) :
    ‖(m:ℂ) • (1 : Op ι) + (1/2:ℝ) • (1 + g * cfc (fun h : ℝ => Real.tanh (u*h/2)) A) -
      (1/2:ℝ) • (1 + g * cfc Real.sign A)‖ ≤ |m| + Real.exp (-u * Real.sqrt (1/2)) := by
  rw [add_sub_assoc, ← smul_sub, add_sub_add_left_eq_sub, ← mul_sub]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, norm_one, mul_one]
  rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
  refine (mul_le_mul_of_nonneg_left (norm_mul_le _ _) (by norm_num : (0:ℝ) ≤ 1/2)).trans ?_
  rw [hg, one_mul]
  linarith only [sign_heat_bound hs hu]

private lemma overlap_contracts {A : Op ι} (hs : Safe A) (g : Op ι) (hg : ‖g‖ = 1) :
    ‖(1/2:ℝ) • (1 + g * cfc Real.sign A)‖ ≤ 1 := by
  have h : ‖cfc Real.sign A‖ ≤ 1 := by
    have ha := Matrix.isHermitian_iff_isSelfAdjoint.mpr hs.self
    rw [ha.cfc_eq]
    change ‖spectral ha.eigenvectorUnitary (Real.sign ∘ ha.eigenvalues)‖ ≤ _
    rw [spectral, twist_norm, Matrix.l2_opNorm_diagonal]
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro i
    simp only [Complex.norm_real, Real.norm_eq_abs, Function.comp_apply]
    rcases Real.sign_apply_eq (ha.eigenvalues i) with h|h|h <;> simp [h]
  rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
  have h' := (norm_add_le (1 : Op ι) (g * cfc Real.sign A)).trans
    (add_le_add le_rfl (norm_mul_le _ _))
  rw [hg, norm_one, one_mul] at h'
  linarith only [h, h']

/-- Every fixed Berezin reading has a common estimate over the entire
gauge-field support. The order of the two factors inside each pair is fixed.
The constant can grow with dimension and the observable. -/
theorem heat_marked_bound {G : Type*} [Ring G] [Algebra ℂ G] (C : Op ι)
    (v : ι → ι → G) (L : G →ₗ[ℂ] ℂ) (g : Op ι) (hg : ‖g‖ = 1) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (A : Op ι) (_ : Safe A) (u m : ℝ), 0 ≤ u → |m| ≤ 1 →
      let D := (1/2:ℝ) • (1 + g * cfc Real.sign A)
      let B := (m:ℂ) • (1 : Op ι) + (1/2:ℝ) • (1 + g * cfc (fun h : ℝ => Real.tanh (u*h/2)) A)
      ‖L (∑ k ∈ Finset.range (Fintype.card ι + 1), (k.factorial : ℂ)⁻¹ •
        ((1/2 : ℂ) • ∑ i, ∑ j, (C * B) i j • v i j) ^ k) -
        L (∑ k ∈ Finset.range (Fintype.card ι + 1), (k.factorial : ℂ)⁻¹ •
        ((1/2 : ℂ) • ∑ i, ∑ j, (C * D) i j • v i j) ^ k)‖ ≤
        K * (|m| + Real.exp (-u * Real.sqrt (1/2))) := by
  obtain ⟨K, hK, lip⟩ := marked_lipschitz C v L 3
  refine ⟨K, hK, ?_⟩
  intro A hs u m hu hm D B
  have hd : ‖D‖ ≤ 1 := overlap_contracts hs g hg
  have hb : ‖B - D‖ ≤ |m| + Real.exp (-u * Real.sqrt (1/2)) := heat_kernel_bound hs g hg hu m
  have ht : Real.exp (-u * Real.sqrt (1/2)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hu) (Real.sqrt_nonneg _))
  have hB : ‖B‖ ≤ 3 := by
    have h := norm_add_le (B - D) D
    rw [sub_add_cancel] at h
    linarith only [h, hd, hb, ht, hm]
  exact (lip B D hB (by linarith only [hd])).trans (mul_le_mul_of_nonneg_left hb hK)
end Paper.Reflection
