import ChargeLimit.EnergySecant
import ChargeLimit.WordDiagonal

/-! Time differentiation is controlled by a single Euclidean
heat difference. Only the reflected Gram equations enter. -/
noncomputable section
open Paper Filter MeasureTheory Set
open scoped Topology InnerProductSpace SchwartzMap
namespace ChargeLimit.Heat
variable {D E : Type} [AddCommGroup D] [Module ℂ D]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {G : Entries D} {S : ℝ → Three → D → D} {s t : ℝ}
open Complex

def heatEntry (G : Entries D) (S : ℝ → Three → D → D) (x : D) (t : ℝ) :=
  (G x (S t 0 x)).re

namespace ShiftLaw
variable (w : ShiftLaw G S)
include w

lemma reflect_left (ht : 0 < t) (a : Three) (x y : D) :
    G (S t a x) y = G x (S t (-a) y) := by rw [w.reflect _ ht,neg_neg]

lemma cross (hs : 0 < s) (ht : 0 < t) (x y : D) :
    G (S s 0 x) (S t 0 y) = G x (S (s+t) 0 y) := by
  rw [w.reflect_left hs,← w.sum _ _ hs ht,neg_zero,add_zero]

lemma sandwiched (hs : 0 < s) (ht : 0 < t) (a b c : Three) (x y : D) :
    G (S t a x) (S s b (S t c y)) = G x (S (s+(t+t)) (b+c-a) y) := by
  rw [w.reflect_left ht,← w.sum _ _ ht hs,← w.sum _ _ (add_pos ht hs) ht,
    show t+s+t=s+(t+t) by ring,show -a+b+c=b+c-a by abel]

lemma midpoint (C : Carrier G) (hs : 0 < s) (ht : 0 < t) (x : D) :
    2 * heatEntry G S x ((s+t)/2) ≤ heatEntry G S x s + heatEntry G S x t := by
  have hd := sq_nonneg ‖C.eval (S (s/2) 0 x) - C.eval (S (t/2) 0 x)‖
  rw [norm_sub_sq (𝕜:=ℂ),C.form,RCLike.re_to_complex,← C.square,← C.square,
    w.cross (half_pos hs) (half_pos ht),w.collapse (half_pos hs),
    w.collapse (half_pos ht),add_halves,add_halves,← add_div] at hd
  unfold heatEntry
  linarith

lemma midpoint_zero (C : Carrier G) (ht : 0 < t) (x : D) :
    2 * heatEntry G S x (t/2) ≤ (G x x).re + heatEntry G S x t := by
  have hd := sq_nonneg ‖C.eval x - C.eval (S (t/2) 0 x)‖
  rw [norm_sub_sq (𝕜:=ℂ),C.form,RCLike.re_to_complex,← C.square,← C.square,
    w.collapse (half_pos ht),add_halves] at hd
  unfold heatEntry
  linarith

theorem energy (C : Carrier G) (ht : 0 < t) (x : D) {H : ℝ}
    (hd : HasDerivAt (heatEntry G S x) (-H) t) :
    t * H ≤ (G x x).re - heatEntry G S x t := by
  refine energy_secant ht (w.midpoint_zero C ht x) ?_ hd
  intro r _ hr
  rw [show t-r/2 = (t-r+t)/2 by ring]
  exact w.midpoint C (sub_pos.mpr hr) ht x

end ShiftLaw
end ChargeLimit.Heat
