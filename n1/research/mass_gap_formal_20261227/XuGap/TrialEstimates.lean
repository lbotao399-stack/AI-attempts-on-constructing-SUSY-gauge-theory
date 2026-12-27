import XuGap.UniformShrinking

/-!
# One choice of the dyadic constants

Put the two physical inequalities on the normalization of the *outer*
energy of the whole trial. This retains the smallness threshold when
the energy and the vacuum depend on one another.
-/
noncomputable section
namespace XuGap

structure TrialEstimates (B G : ℝ → ℝ) (C T r : ℝ) : Prop where
  coeff : 0 ≤ C
  field : ∀ E, 0 ≤ B E
  grad : ∀ E, 0 ≤ G E
  mono : ∀ x y, 0 < x → x ≤ y → B x ≤ B y
  split : ∀ E, 0 < E → E ≤ r → ∀ m : ℕ,
    B E ≤ C * (E^5 * (1/2:ℝ)^(3*m) + 2^(2*m) * G E / E)
  quad : ∀ e, 0 < e → e ≤ r → ∀ l : ℕ, 2 ≤ l → ∀ n : ℕ,
    G (band e (n+1)) ≤
      C * 2^(4*l + 8*n) * (B (band e n) * B (band e n)) / e^4 +
      T * (1/2:ℝ)^(44*l + 40*n) * e^6

theorem TrialEstimates.normalize {B G : ℝ → ℝ} {C T e r : ℝ}
    (a : TrialEstimates B G C T r) (he : 0 < e) (hr : e ≤ r) :
    TrialBounds B G (2*C) T e := by
  have hC := a.coeff
  refine ⟨he,a.field,a.grad,fun n => a.mono _ _ (by positivity) (band_range he n).1,?_,?_⟩
  · intro n m
    let E := band e (n+1)
    let s := (1/2:ℝ)^(3*m)
    let t := 2^(2*m) * (G E / e^6)
    obtain ⟨hl,hu⟩ : e/2 ≤ E ∧ E ≤ e := band_range he (n+1)
    have hp : 0 < E := by linarith
    have hs : 0 ≤ s := by unfold s; positivity
    have ht : 0 ≤ t := by have := a.grad E; unfold t; positivity
    have h₁ : (E/e)^5 ≤ 2 := (pow_le_one₀ (by positivity)
      ((div_le_one he).mpr hu) (n := 5)).trans (by norm_num)
    have h₂ : e/E ≤ 2 := (div_le_iff₀ hp).mpr (by linarith)
    calc
      _ ≤ C * (E^5 * s + 2^(2*m) * G E / E) / e^5 :=
        div_le_div_of_nonneg_right (a.split E hp (hu.trans hr) m) (by positivity)
      _ = C * ((E/e)^5 * s + (e/E)*t) := by unfold t; field_simp; ring
      _ ≤ C * (2*s + 2*t) := by gcongr
      _ = (2*C) * (s + t) := by ring
  intro l hl n
  have hm := div_le_div_of_nonneg_right (a.quad e he hr l hl n)
    (pow_pos he 6).le
  refine hm.trans ?_
  rw [add_div,mul_div_cancel_right₀ _ (pow_pos he 6).ne']
  refine add_le_add ?_ le_rfl
  have hc : C ≤ 2*C := by linarith
  calc
    _ = C * 2^(4*l+8*n) * ((B (band e n)/e^5) * (B (band e n)/e^5)) := by
      rw [div_div,mul_div_assoc,div_mul_div_comm,show e^4*e^6=e^5*e^5 by ring]
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (by positivity))
      (mul_self_nonneg _)

#print axioms XuGap.TrialEstimates.normalize
end XuGap
