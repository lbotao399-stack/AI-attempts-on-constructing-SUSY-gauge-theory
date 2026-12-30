import LoFirstClaim
import LoIncrement
import LoOrbit

/-!
# Complex differentiability without a joint operator norm derivative
-/
noncomputable section
open MeasureTheory Filter Topology Set Asymptotics
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory LorentzGerm
namespace LorentzFirst
variable {T : Theory} {G : ℝ → T.H}

def continuation (T : Theory) (G : ℝ → T.H) (z : ℂ) : T.H :=
  T.U.lor (boost (-z.im)) (G z.re)

theorem move (T : Theory) (G : ℝ → T.H) (z w : ℂ) :
    continuation T G (z+w) =
    T.U.lor (boost (-z.im)) (T.U.lor (boost (-w.im)) (G (z.re+w.re))) := by
  rw [continuation,Complex.add_im,Complex.add_re,show -(z.im + w.im) = -z.im + -w.im by ring,boost_add,map_mul]
  rfl

theorem derivative {z : ℂ} (h : Tangent T G z.re) :
    DifferentiableAt ℂ (continuation T G) z := by
  obtain ⟨q,realStep,imagStep⟩ := h
  refine HasDerivAt.differentiableAt (f' := T.U.lor (boost (-z.im)) q) ?_
  rw [hasDerivAt_iff_isLittleO_nhds_zero] at realStep imagStep ⊢
  refine IsLittleO.of_bound ?_
  intro ε p
  have r : Tendsto Complex.re (𝓝 0) (𝓝 0) := Complex.continuous_re.tendsto 0
  have i : Tendsto Complex.im (𝓝 0) (𝓝 0) := Complex.continuous_im.tendsto 0
  have e : 0 < ε/3 := by positivity
  filter_upwards [r.eventually (realStep.def e),i.eventually (imagStep.def e),
    small_change (T := T) q p] with w a b c
  change ‖continuation T G (z+w) - continuation T G z - w • T.U.lor (boost (-z.im)) q‖ ≤ ε * ‖w‖
  rw [move,continuation]
  apply estimate (T := T) _ _ _ _ _ _ p a _ c
  simpa [boost_zero] using b

#print axioms LorentzFirst.continuation
#print axioms LorentzFirst.move
#print axioms LorentzFirst.derivative
end LorentzFirst
