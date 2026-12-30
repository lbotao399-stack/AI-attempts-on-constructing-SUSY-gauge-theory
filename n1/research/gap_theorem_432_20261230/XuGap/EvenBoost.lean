import XuGap.BandActions
import XuGap.ChargeBounds
import XuGap.OddBoost

/-!
# Xu §6 and C.2. Even fields on an admissible transfer patch

The inverse derivative is built from the patch, independently
of both the energy and the transfer scale.
-/

noncomputable section

open MeasureTheory Real Filter Topology

open scoped SchwartzMap FourierTransform ContDiff ENat InnerProductSpace

namespace XuGap

variable {E τ s j : ℝ}

variable {K R : ℝ}

theorem even_power (he : 0 < E) (ht : 0 < τ) (C j : ℝ) :
    √E * (C * E^(j+1/2+1) * (τ/E)^((3:ℝ)/2)) =
      τ * (C * E^(j+1) * √(τ/E)) := by
  rw [show j+1/2+1 = (j+1)+1/2 by ring, Real.rpow_add he (j+1),
    ← Real.sqrt_eq_rpow, show (3:ℝ)/2 = 1+1/2 by norm_num,
    Real.rpow_add (div_pos ht he),Real.rpow_one,← Real.sqrt_eq_rpow]
  calc
    _ = √E^2 * (τ/E) * (C * E^(j+1) * √(τ/E)) := by ring
    _ = _ := by rw [Real.sq_sqrt he.le,mul_div_cancel₀ _ he.ne']

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {A : Momentum → H →L[ℂ] H} {P Q V : H →L[ℂ] H} {v : Momentum}

theorem bandAct_bound (h : ‖Q‖ ≤ 2*√E) (p : Bool) {X : H →L[ℂ] H} {M : ℝ}
    (hx : ‖X‖ ≤ M) : ‖bandAct Q p X‖ ≤ 4*√E*M := by
  refine (rotated_norm Q X p).trans (mul_le_mul ?_ hx (norm_nonneg _) (by positivity))
  linarith

variable [CompleteSpace H]

theorem even_boost_divided (he : 0 < E) (he' : E ≤ 1) (ht : 0 < τ) (hr : 0 < R)
    (a : RegularBand A) (hm : Q * V + V * Q = (2:ℂ) • P)
    (hp : ∀ x, HasLineDerivAt ℝ A (translationAction P (A x)) x v)
    (hq : ‖Q‖ ≤ 2*√E) (hv : ‖V‖ ≤ 2*√E)
    (q : OddBoost E (j+1/2) K (fun x => bandAct Q false (A x)))
    (u : OddBoost E (j+1/2) K (fun x => bandAct V false (A x)))
    {g d : 𝓢(Momentum, ℂ)} (hd : ∀ k, d k * (⟪k,v⟫_ℝ : ℂ) = g k)
    (hs : ∀ k, d k ≠ 0 → ‖k‖ ≤ R) :
    ‖shellRead g τ A‖ ≤ 4 * oddPatchCost d K R * E^(j+1) * √(τ/E) := by
  have b := bandAct_bound hq true (u.bound he he' ht hr hs)
  have c := bandAct_bound hv true (q.bound he he' ht hr hs)
  have h := (norm_add_le _ _).trans (add_le_add b c)
  rw [← a.read_mixed hm,
    norm_smul (2:ℂ) (shellRead d τ (fun x => translationAction P (A x))), Complex.norm_ofNat,
    shell_derivative_norm a (a.derivative hm) hp ht hd, mul_assoc 4,even_power he ht] at h
  apply le_of_mul_le_mul_left _ ht
  linarith

end XuGap
