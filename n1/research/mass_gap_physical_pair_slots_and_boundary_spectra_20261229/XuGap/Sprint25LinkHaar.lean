import XuGap.ActualFiniteSU2OverlapU01
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Group.Integral

/-!
One-link translation of the original U01 product Haar measure. The test function
includes every non-Haar factor. The differentiability condition concerns only
its restriction to one real curve through each configuration.
-/
namespace XuGap.Sprint25

open MeasureTheory Filter Metric
open XuGap.ActualFiniteSU2OverlapU01
open scoped Topology
noncomputable section

variable {n : ℕ}

/-- Translation at exactly one positive link. -/
def shiftLink (e : Link n) (g : SU2) (U : Config n) : Config n :=
  (fun i => if i = e then g else 1 : Config n) * U

theorem shiftLink_apply (e : Link n) (g : SU2) (U : Config n) (i : Link n) :
    shiftLink e g U i = if i = e then g * U i else U i := by
  by_cases h : i = e <;> simp [shiftLink, h]

theorem integral_shiftLink (e : Link n) (g : SU2) (F : Config n → ℝ) :
    (∫ U, F (shiftLink e g U) ∂linkMeasure n) = ∫ U, F U ∂linkMeasure n := by
  unfold linkMeasure shiftLink
  exact integral_mul_left_eq_self F _

/-- Vanishing of a directional derivative in the original product Haar law.
No independence of the fermion or gauge factors is used. -/
theorem integral_link_deriv (e : Link n) (g : ℝ → SU2) (hg : g 0 = 1)
    (F G : Config n → ℝ) (hF : Continuous F) (hG : Continuous G)
    (hder : ∀ (U : Config n) (t : ℝ),
      HasDerivAt (fun s => F (shiftLink e (g s) U)) (G (shiftLink e (g t) U)) t) :
    (∫ U, G U ∂linkMeasure n) = 0 := by
  letI : IsFiniteMeasure (linkMeasure n) := by unfold linkMeasure; infer_instance
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hG.continuousOn
  have hc (t : ℝ) : Continuous (shiftLink e (g t)) :=
    continuous_const.mul continuous_id
  have h0 (U : Config n) : shiftLink e (g 0) U = U := by
    ext i : 1
    simp [shiftLink_apply, hg]
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := linkMeasure n) (x₀ := (0 : ℝ)) (bound := fun _ => C)
    (F := fun t U => F (shiftLink e (g t) U))
    (F' := fun t U => G (shiftLink e (g t) U))
    (show (0 : ℝ) < 1 by exact zero_lt_one)
    (Eventually.of_forall fun t => (hF.comp (hc t)).aestronglyMeasurable)
    ((hF.comp (hc 0)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (hG.comp (hc 0)).aestronglyMeasurable
    (Eventually.of_forall fun U t _ => hC _ (Set.mem_univ _))
    (integrable_const C) (Eventually.of_forall fun U t _ => hder U t)
  have hd := h.2
  simp only [integral_shiftLink] at hd
  exact hd.unique (hasDerivAt_const _ _)

end
end XuGap.Sprint25

#print axioms XuGap.Sprint25.shiftLink_apply
#print axioms XuGap.Sprint25.integral_shiftLink
#print axioms XuGap.Sprint25.integral_link_deriv
