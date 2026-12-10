import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Convex.Function
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

open scoped BigOperators
namespace D06R132SoftCoherentShift

/-- Global one-dimensional semiconvexity controls the likelihood
extrapolation even though the original log weight need not be convex. -/
theorem semiconvexSecant (h : ℝ → ℝ) (K q t : ℝ)
    (hq : 1 ≤ q)
    (hcv : ConvexOn ℝ Set.univ (fun s : ℝ => h s + (K/2)*s^2)) :
    (1-q)*h 0 + q*h t ≤ h (q*t) + (K/2)*q*(q-1)*t^2 := by
  have hqp : 0 < q := by linarith
  have hq0 : q ≠ 0 := ne_of_gt hqp
  have ha : 0 ≤ 1 - q⁻¹ := by
    have : q⁻¹ ≤ (1 : ℝ) := (inv_le_one_of_one_le₀ hq)
    linarith
  have hb : 0 ≤ q⁻¹ := inv_nonneg.mpr hqp.le
  unfold ConvexOn at hcv
  rcases hcv with ⟨_, hc⟩
  have hh := hc (x := 0) (Set.mem_univ _) (y := q*t) (Set.mem_univ _)
    (a := 1 - q⁻¹) (b := q⁻¹) ha hb (by ring)
  have ht : (1-q⁻¹)*(0:ℝ) + q⁻¹*(q*t) = t := by field_simp; ring
  change h ((1-q⁻¹)*0 + q⁻¹*(q*t)) + (K/2)*((1-q⁻¹)*0 + q⁻¹*(q*t))^2 ≤
    (1-q⁻¹)*(h 0 + (K/2)*0^2) + q⁻¹*(h (q*t) + (K/2)*(q*t)^2) at hh
  rw [ht] at hh
  have hh' := mul_le_mul_of_nonneg_left hh hqp.le
  have hinv : q*q⁻¹ = 1 := mul_inv_cancel₀ hq0
  have hinv' : q*(1-q⁻¹)=q-1 := by calc
    q*(1-q⁻¹)=q-q*q⁻¹ := by ring
    _ = q-1 := by rw [hinv]
  have hRight : q*((1-q⁻¹)*(h 0+K/2*0^2)+q⁻¹*(h (q*t)+K/2*(q*t)^2)) =
      (q-1)*(h 0+K/2*0^2) + (h (q*t)+K/2*(q*t)^2) := by
    calc
      q*((1-q⁻¹)*(h 0+K/2*0^2)+q⁻¹*(h (q*t)+K/2*(q*t)^2)) =
        q*(1-q⁻¹)*(h 0+K/2*0^2)+q*q⁻¹*(h (q*t)+K/2*(q*t)^2) := by ring
      _ = _ := by rw [hinv', hinv, one_mul]
  rw [hRight] at hh'
  nlinarith

/-- Exact finite analogue of exponentiating the secant bound and
integrating on the Haar reference. Reindexing by the true q-step
bijection is essential; the likelihood need not have a pointwise
minorization or independent coordinates. -/
theorem likelihoodMoment {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (T Tq : ι ≃ ι) (K : ℝ) (q : ℕ)
    (hprice : ∀ x, w x * (w (T x) / w x)^q ≤ K*w (Tq x)) :
    (∑ x, w x * (w (T x)/w x)^q) ≤ K*∑ x, w x := by
  calc
    (∑ x, w x * (w (T x)/w x)^q) ≤ ∑ x, K*w (Tq x) :=
      Finset.sum_le_sum fun x _ => hprice x
    _ = K*∑ x, w x := by
      rw [← Finset.mul_sum, Equiv.sum_comp Tq w]

#print axioms semiconvexSecant
#print axioms likelihoodMoment
end D06R132SoftCoherentShift
