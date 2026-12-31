import ChargeLimit.WordGradient

/-! The error in adding two spatial increments is second order
in reflected vector increments. No generator domain is used. -/
noncomputable section
open Paper Filter MeasureTheory Set
open scoped Topology InnerProductSpace SchwartzMap
namespace ChargeLimit.Heat
variable {D E : Type} [AddCommGroup D] [Module ℂ D]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {G : Entries D} {S : ℝ → Three → D → D} {s t : ℝ}
open Complex

namespace ShiftLaw
variable (w : ShiftLaw G S)
include w

lemma opposite (ht : 0 < t) (x : D) (a b : Three) :
    G (S (t/2) (-a) x) (S (t/2) b x) = G x (S t (a+b) x) := by
  rw [w.reflect_left (half_pos ht),neg_neg,← w.sum _ _ (half_pos ht) (half_pos ht),
    add_halves]

theorem residual (C : Carrier G) (ht : 0 < t) (x : D) (a b : Three) :
    ‖G x (S t (a+b) x) - (G x (S t a x) + G x (S t b x) - G x (S t 0 x))‖ ≤
      2 * (G x (S t 0 x)).re - (G x (S t a x) + G x (S t b x)).re := by
  let e (z : Three) := C.eval (S (t/2) z x)
  let u := e (-a) - e 0
  let v := e b - e 0
  have h₁ : G (S (t/2) (-a) x) (S (t/2) 0 x) = G x (S t a x) := by
    simpa using w.opposite ht x a 0
  have h₂ : G (S (t/2) 0 x) (S (t/2) b x) = G x (S t b x) := by
    simpa using w.opposite ht x 0 b
  have he (d : Three) : G (S (t/2) d x) (S (t/2) d x) = G x (S t 0 x) := by
    rw [w.collapse (half_pos ht),add_halves]
  have hu : ‖u‖ ^ 2 = 2 * ((G x (S t 0 x)).re - (G x (S t a x)).re) := by
    dsimp only [u,e]
    rw [norm_sub_sq (𝕜:=ℂ),C.form,RCLike.re_to_complex,← C.square,← C.square,he,he,h₁]
    ring
  have hv : ‖v‖ ^ 2 = 2 * ((G x (S t 0 x)).re - (G x (S t b x)).re) := by
    dsimp only [v,e]
    rw [norm_sub_rev,norm_sub_sq (𝕜:=ℂ),C.form,RCLike.re_to_complex,
      ← C.square,← C.square,he,he,h₂]
    ring
  have hi : ⟪u,v⟫_ℂ = G x (S t (a+b) x) -
      (G x (S t a x) + G x (S t b x) - G x (S t 0 x)) := by
    dsimp only [u,v,e]
    simp only [inner_sub_left,inner_sub_right,C.form,w.opposite ht,h₂,he,add_zero]
    abel
  rw [← hi,add_re]
  exact (norm_inner_le_norm u v).trans (by nlinarith only [hu,hv,sq_nonneg (‖u‖-‖v‖)])

end ShiftLaw
end ChargeLimit.Heat
