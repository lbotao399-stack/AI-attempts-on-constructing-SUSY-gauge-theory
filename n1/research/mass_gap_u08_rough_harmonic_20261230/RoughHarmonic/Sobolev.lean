import RoughHarmonic.Axes
import Mathlib.Analysis.Normed.Group.Basic

/-!
# Discrete Sobolev inequality at the four-dimensional exponent

The constants are absolute. The count of sites enters through 1/(n+1).
Transport can include the antiperiodic sign on the wrapping link.
-/
namespace RoughHarmonic
noncomputable section
variable {n : ℕ}

def IsAxis (e : Equiv.Perm (Grid n)) : Prop :=
  e = firstAxis n ∨ e = secondAxis n ∨ e = thirdAxis n ∨ e = fourthAxis n

theorem cancel_fourth (s m : ℝ) (hs : 0 ≤ s)
    (h : s^3 ≤ (Real.sqrt s * m)^4) : s ≤ m^4 := by
  rcases hs.eq_or_lt with hs | hs
  · exact hs.symm.trans_le (by positivity)
  have hsqrt : (Real.sqrt s)^4 = s^2 := by
    rw [show 4 = 2 * 2 from rfl, pow_mul, Real.sq_sqrt hs.le]
  rw [mul_pow, hsqrt, show s^3 = s^2*s by ring] at h
  exact le_of_mul_le_mul_left h (by positivity)

theorem discrete_sobolev (σ : Equiv.Perm (Axis n)) (hσ : Forward σ)
    (v : Grid n → ℝ) (hv : ∀ x, 0 ≤ v x) (g : ℝ)
    (hg : ∀ e, IsAxis e → edgeCost σ v e ≤ g) :
    (∑ x, v x ^ 4) ≤ (Real.sqrt (∑ x, v x ^ 2) / (n+1 : ℝ) + 3*g)^4 := by
  let cap := Real.sqrt (∑ x, v x ^ 4) *
    (Real.sqrt (∑ x, v x ^ 2) / (n+1 : ℝ) + 3*g)
  have hh : ∀ e, IsAxis e → lineTotal σ v e ≤ cap :=
    fun e he => line_total_bound σ v e g (hg e he)
  have hn (e : Equiv.Perm (Grid n)) : 0 ≤ lineTotal σ v e :=
    Finset.sum_nonneg fun _ _ => budget_nonneg _ _ (fun _ => hv _)
  have h₁ := hh (firstAxis n) (Or.inl rfl)
  have h₂ := hh (secondAxis n) (Or.inr (Or.inl rfl))
  have h₃ := hh (thirdAxis n) (Or.inr (Or.inr (Or.inl rfl)))
  have h₄ := hh (fourthAxis n) (Or.inr (Or.inr (Or.inr rfl)))
  have hncap := (hn _).trans h₁
  have h₁₂ := mul_le_mul h₁ h₂ (hn _) hncap
  have h₁₂₃ := mul_le_mul h₁₂ h₃ (hn _) (mul_nonneg hncap hncap)
  apply cancel_fourth _ _ (by positivity)
  refine (grid_cubes σ hσ v hv).trans ?_
  change _ ≤ cap ^ 4
  rw [show cap^4 = cap * cap * cap * cap by ring]
  exact mul_le_mul h₁₂₃ h₄ (hn _) (mul_nonneg (mul_nonneg hncap hncap) hncap)

variable {H : Type*} [NormedAddCommGroup H]

/-- Any isometry at the origin works here. -/
theorem scalar_edge (T : H → H) (ht : ∀ u, ‖T u‖ = ‖u‖) (a b : H) :
    (‖a‖ - ‖b‖)^2 ≤ ‖T a - b‖ ^ 2 := by
  rw [← ht a, ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_norm_sub_norm_le _ _) 2

def along (e : Equiv.Perm (Grid n)) (u : Grid n → H)
    (t : Transverse n) (i : Axis n) : H := u (e (t.1,t.2.1,t.2.2,i))

def covariantEnergy (σ : Equiv.Perm (Axis n)) (u : Grid n → H)
    (e : Equiv.Perm (Grid n)) (T : Transverse n → Axis n → H → H) : ℝ :=
  ∑ t, ∑ i, ‖T t i (along e u t (σ i)) - along e u t i‖ ^ 2

/-- Covariant counting-norm version. Each directional energy is bounded
by the same g squared, with no choice of a periodic spin frame. -/
theorem covariant_sobolev (σ : Equiv.Perm (Axis n)) (hσ : Forward σ)
    (u : Grid n → H) (g : ℝ) (hg : 0 ≤ g)
    (ht : ∀ e, IsAxis e → ∃ T : Transverse n → Axis n → H → H,
      (∀ t i v, ‖T t i v‖ = ‖v‖) ∧ covariantEnergy σ u e T ≤ g ^ 2) :
    (∑ x, ‖u x‖ ^ 4) ≤ (Real.sqrt (∑ x, ‖u x‖ ^ 2) / (n+1 : ℝ) + 3*g)^4 := by
  refine discrete_sobolev σ hσ (fun x => ‖u x‖) (fun _ => norm_nonneg _) g ?_
  intro e he
  obtain ⟨T, hT, hG⟩ := ht e he
  unfold edgeCost
  refine (Real.sqrt_le_sqrt ((le_trans ?_ hG))).trans_eq (Real.sqrt_sq hg)
  exact Finset.sum_le_sum fun t _ => Finset.sum_le_sum fun i _ =>
    scalar_edge (T t i) (hT t i) (along e u t (σ i)) (along e u t i)

end
end RoughHarmonic

#print axioms RoughHarmonic.cancel_fourth
#print axioms RoughHarmonic.discrete_sobolev
#print axioms RoughHarmonic.scalar_edge
#print axioms RoughHarmonic.covariant_sobolev
