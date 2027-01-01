import XuGap.AngularCover
import XuGap.EvenBoost

/-!
# Odd and even estimates on the full angular shell

The energy and the transfer radius are parameters of the orbit
family. The choice of directions, reciprocal kernels and costs
is independent of them.
-/

noncomputable section

open MeasureTheory Real Filter Topology

open scoped SchwartzMap FourierTransform ContDiff ENat InnerProductSpace

namespace XuGap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

variable [CompleteSpace H] {m n : ℕ} {α : Type*}
    {e τ : α → ℝ} {j R : ℝ} {χ : CompactTransfer}
    {A : α → SpinSlots m n →ₗ[ℂ] Momentum → H →L[ℂ] H}

def unitNull (z : ℂ) := (nullChart z 0)⁻¹ • nullChart z

theorem unitNull_time (z : ℂ) : unitNull z 0 = 1 := by
  rw [unitNull,PiLp.smul_apply,smul_eq_mul,inv_mul_cancel₀ (nullChart_future z).1.ne']

theorem unitNull_nonzero {z : ℂ} {k : Momentum} (hk : ⟪k,nullChart z⟫_ℝ ≠ 0) :
    ⟪k,unitNull z⟫_ℝ ≠ 0 := by
  rw [unitNull,real_inner_smul_right]
  exact mul_ne_zero (inv_ne_zero (nullChart_future z).1.ne') hk

structure EvenDirection (e j K : ℝ) (v : Momentum) (A : Momentum → H →L[ℂ] H) where
  Q : H →L[ℂ] H
  bar : H →L[ℂ] H
  P : H →L[ℂ] H
  mixed : Q * bar + bar * Q = (2:ℂ) • P
  boundQ : ‖Q‖ ≤ 2*√e
  boundBar : ‖bar‖ ≤ 2*√e
  deriv : ∀ x, HasLineDerivAt ℝ A (translationAction P (A x)) x v
  innerQ : OddBoost e (j+1/2) K (fun x => bandAct Q false (A x))
  innerBar : OddBoost e (j+1/2) K (fun x => bandAct bar false (A x))

def EvenDirections (A : α → SpinSlots m n →ₗ[ℂ] Momentum → H →L[ℂ] H)
    (e : α → ℝ) (j : ℝ) :=
  ∀ z : ℂ, ∃ K : ℝ, ∀ p,
    Nonempty (EvenDirection (e p) j K (unitNull z) (A p (extremal m n z)))

theorem radius_of_subtest {g : CompactTransfer} (hg : tsupport g.f ⊆ tsupport χ.f)
    (hs : ∀ k, χ.f k ≠ 0 → ‖k‖ ≤ R) (k : Momentum) (hk : g.test k ≠ 0) : ‖k‖ ≤ R := by
  have hc : tsupport χ.f ⊆ {p : Momentum | ‖p‖ ≤ R} :=
    closure_minimal (fun p h => hs p h) (isClosed_le continuous_norm continuous_const)
  exact hc (hg (subset_closure hk))

theorem even_angular (he : ∀ p, 0 < e p) (he' : ∀ p, e p ≤ 1)
    (ht : ∀ p, 0 < τ p) (a : ∀ p X, RegularBand (A p X)) (h : EvenDirections A e j)
    (ho : 0 ∉ tsupport χ.f) (hr : 0 < R) (hs : ∀ k, χ.f k ≠ 0 → ‖k‖ ≤ R)
    (X : SpinSlots m n) :
    ∃ C : ℝ, ∀ p, ‖shellRead χ.test (τ p) (A p X)‖ ≤
      C * ((e p)^(j+1) * √(τ p/e p)) := by
  refine angular_estimate A a τ _ χ ho ?_ X
  intro g hg z hv
  obtain ⟨K,b⟩ := h z
  obtain ⟨d,hd,hs'⟩ := patch_divide g (unitNull z)
    (fun k hk => unitNull_nonzero (hv k hk))
  refine ⟨4 * oddPatchCost d K R,fun p => ?_⟩
  obtain ⟨u⟩ := b p
  rw [← mul_assoc]
  exact even_boost_divided (he p) (he' p) (ht p) hr (a p _) u.mixed u.deriv
    u.boundQ u.boundBar u.innerQ u.innerBar hd
    (fun k hk => radius_of_subtest hg hs k (hs' k hk))

end XuGap
