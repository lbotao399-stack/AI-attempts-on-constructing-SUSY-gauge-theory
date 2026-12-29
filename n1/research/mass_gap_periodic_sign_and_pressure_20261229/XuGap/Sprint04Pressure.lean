import XuGap.Sprint04FermionSlots
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
Transport the modulus of the finite Wick polynomial along the formal
covariance interpolation. Normalized estimates are used only off its zeros.
The physical path derivative and the two normalized response estimates
are explicit inputs to the last theorem.
-/
noncomputable section
open scoped InnerProductSpace InnerProduct
open Set
namespace XuGap.Sprint04

variable {Z Z' : ℝ → ℂ} {B : ℝ}

/-- An integrating factor for the squared modulus also works at zeros,
where the derivative of that square vanishes without dividing by Z. -/
theorem modulus_floor
    (hd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt Z (Z' t) t)
    (hb : ∀ t ∈ Icc (0 : ℝ) 1, Z t ≠ 0 → ‖Z' t‖ ≤ B * ‖Z t‖)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖Z 0‖ ≤ Real.exp (B * t) * ‖Z t‖ := by
  let f (x : ℝ) := Real.exp (2 * B * x) * ‖Z x‖ ^ 2
  let g (x : ℝ) := Real.exp (2 * B * x) * (2 * B) * ‖Z x‖ ^ 2 +
    Real.exp (2 * B * x) * (2 * ⟪Z x, Z' x⟫_ℝ)
  have df (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : HasDerivAt f (g x) x := by
    have de : HasDerivAt (fun y : ℝ => 2 * B * y) (2 * B) x := by
      simpa only [mul_one] using (hasDerivAt_id' x).const_mul (2 * B)
    exact de.exp.mul (hd x hx).norm_sq
  have hg (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : 0 ≤ g x := by
    have hi : 0 ≤ B * ‖Z x‖ ^ 2 + ⟪Z x, Z' x⟫_ℝ := by
      by_cases h : Z x = 0
      · simp [h]
      have h' := (abs_real_inner_le_norm (Z x) (Z' x)).trans
        (mul_le_mul_of_nonneg_left (hb x hx h) (norm_nonneg _))
      linarith [(abs_le.mp h').1]
    calc
      _ ≤ 2 * Real.exp (2 * B * x) * (B * ‖Z x‖ ^ 2 + ⟪Z x, Z' x⟫_ℝ) :=
        mul_nonneg (by positivity) hi
      _ = g x := by unfold g; ring
  have hm : MonotoneOn f (Icc (0 : ℝ) 1) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      (fun x hx => (df x hx).continuousAt.continuousWithinAt)
      (fun x hx => (df x (interior_subset hx)).hasDerivWithinAt)
      (fun x hx => hg x (interior_subset hx))
  have h := hm (left_mem_Icc.mpr zero_le_one) ht ht.1
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow, sq (Real.exp _), ← Real.exp_add, ← two_mul, ← mul_assoc]
  simpa only [f, mul_zero, Real.exp_zero, one_mul] using h

theorem log_pressure
    (hd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt Z (Z' t) t)
    (hb : ∀ t ∈ Icc (0 : ℝ) 1, Z t ≠ 0 → ‖Z' t‖ ≤ B * ‖Z t‖)
    (h0 : Z 0 ≠ 0) :
    (∀ t ∈ Icc (0 : ℝ) 1, Z t ≠ 0) ∧
    |Real.log ‖Z 1‖ - Real.log ‖Z 0‖| ≤ B := by
  have hn (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : Z t ≠ 0 := by
    intro hz
    have h := modulus_floor hd hb ht
    rw [hz, norm_zero, mul_zero] at h
    exact (not_le_of_gt (norm_pos_iff.mpr h0)) h
  refine ⟨hn, ?_⟩
  have rev (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : 1 - x ∈ Icc (0 : ℝ) 1 :=
    ⟨sub_nonneg.mpr hx.2, sub_le_self _ hx.1⟩
  have dr (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :
      HasDerivAt (fun t => Z (1 - t)) (-Z' (1 - x)) x := by
    have hh : HasDerivAt (fun y : ℝ => 1 - y) (-1) x := by
      simpa using (hasDerivAt_id' x).const_sub (1 : ℝ)
    simpa only [Function.comp_def, neg_one_smul] using (hd _ (rev x hx)).scomp x hh
  have hr := modulus_floor (B := B) dr (fun x hx h => by
    rw [norm_neg]
    exact hb _ (rev x hx) h) (right_mem_Icc.mpr zero_le_one)
  have hl := modulus_floor hd hb (right_mem_Icc.mpr zero_le_one)
  simp only [sub_zero, sub_self, mul_one] at hr hl
  have p := norm_pos_iff.mpr h0
  have q := norm_pos_iff.mpr (hn 1 (right_mem_Icc.mpr zero_le_one))
  have l := Real.log_le_log p hl
  have r := Real.log_le_log q hr
  rw [Real.log_mul (Real.exp_pos _).ne' q.ne', Real.log_exp] at l
  rw [Real.log_mul (Real.exp_pos _).ne' p.ne', Real.log_exp] at r
  exact abs_le.mpr ⟨by linarith, by linarith⟩

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The response is the complete normalized two-leg derivative. The first
term is the insertion of the difference of the two normal-ordered logs. -/
theorem same_exterior_pressure {C D : Op E} {r j g : ℝ}
    (htr : TraceBound (D - C) r) (I : ℝ → ℂ) (Γ : ℝ → Op E)
    (hd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt Z (Z' t) t)
    (hresp : ∀ t ∈ Icc (0 : ℝ) 1, Z t ≠ 0 →
      Z' t = (I t + tr ((D - C) * Γ t)) * Z t ∧ ‖I t‖ ≤ j ∧ ‖Γ t‖ ≤ g)
    (h0 : Z 0 ≠ 0) :
    (∀ t ∈ Icc (0 : ℝ) 1, Z t ≠ 0) ∧
    |Real.log ‖Z 1‖ - Real.log ‖Z 0‖| ≤ j + r * g := by
  refine log_pressure hd (fun t ht hz => ?_) h0
  obtain ⟨he, hi, hg⟩ := hresp t ht hz
  rw [he, norm_mul]
  exact mul_le_mul_of_nonneg_right ((norm_add_le _ _).trans
    (add_le_add hi ((htr.test _).trans (mul_le_mul_of_nonneg_left hg
      ((norm_nonneg _).trans htr.op))))) (norm_nonneg _)

end XuGap.Sprint04

#print axioms XuGap.Sprint04.modulus_floor
#print axioms XuGap.Sprint04.log_pressure
#print axioms XuGap.Sprint04.same_exterior_pressure
