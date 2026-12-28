import XuGap.ZeroCollar
import XuGap.ColorArc

/-!
# One original link at a time

All unmarked links are fixed. Products and Haar invariance are
literal identities on the U01 configuration type.
-/

noncomputable section
open Matrix Filter Topology MeasureTheory
open scoped Matrix.L2OpNorm
namespace XuGap
open ActualFiniteSU2OverlapU01

variable {n : ℕ} (l : Link n) (a : Fin 3)

def arcMultiplier (t : ℝ) : Config n := fun e => if e = l then colorArc a t else 1

def oneLinkPath (z : ℝ × Config n) : Config n := arcMultiplier l a z.1 * z.2

theorem oneLink_zero (U : Config n) : oneLinkPath l a (0,U) = U := by
  funext e
  simp [oneLinkPath,arcMultiplier,colorArc_zero]

theorem oneLink_regular : LinkRegular (oneLinkPath l a) := by
  intro p e
  have hs : PathC1 (fun z : ℝ × Config n => fundamental (z.2 e)) p :=
    pathC1_static (w := fun V : Config n => fundamental (V e))
      (ActualU1GaugeContinuityU01.fundamental_continuous.comp (continuous_apply e)).continuousAt
  change PathC1 (fun z : ℝ × Config n => fundamental (arcMultiplier l a z.1 e) *
    fundamental (z.2 e)) p
  refine PathC1.mul ?_ hs
  by_cases he : e = l
  · simp only [arcMultiplier,if_pos he]
    exact colorArc_regular a
  · simp only [arcMultiplier,if_neg he]
    exact pathC1_const _

def linkAction {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Config n → E) (U : Config n) : E :=
  pathSpeed (fun z => f (oneLinkPath l a z)) (0,U)

theorem linkAction_fundamental (e : Link n) (U : Config n) :
    linkAction l a (fun V => fundamental (V e)) U =
      if e = l then linkGenerator a * fundamental (U e) else 0 := by
  change deriv (fun t => fundamental (arcMultiplier l a t e) * fundamental (U e)) 0 = _
  by_cases he : e = l
  · simp only [arcMultiplier,if_pos he]
    exact ((colorArc_tangent a).mul_const _).deriv
  · simp only [arcMultiplier,if_neg he]
    exact (hasDerivAt_const 0 _).deriv

theorem oneLink_haar {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Config n → E) (t : ℝ) :
    (∫ U, f (oneLinkPath l a (t,U)) ∂linkMeasure n) = ∫ U, f U ∂linkMeasure n := by
  letI : (linkMeasure n).IsMulLeftInvariant := by unfold linkMeasure; infer_instance
  exact integral_mul_left_eq_self f (arcMultiplier l a t)

theorem linkAction_haar_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Config n → E)
    (h : ∀ p, PathC1 (fun z => f (oneLinkPath l a z)) p) :
    Integrable (linkAction l a f) (linkMeasure n) ∧
    (∫ U, linkAction l a f U ∂linkMeasure n) = 0 := by
  letI : IsProbabilityMeasure (linkMeasure n) := by unfold linkMeasure; infer_instance
  exact ⟨(path_integral_derivative _ h 0).1,
    invariant_path_zero _ h (oneLink_haar l a f) 0⟩

end XuGap

#print axioms XuGap.oneLink_zero
#print axioms XuGap.oneLink_regular
#print axioms XuGap.linkAction_fundamental
#print axioms XuGap.oneLink_haar
#print axioms XuGap.linkAction_haar_zero
