import OsClockCalc
import OsFactor

/-!
# The regularized isometries extend from the dense range
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate NNReal
open GoT
namespace OsReflection
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {A : H →L[ℂ] H}
variable {B : ℝ → H →L[ℂ] H}

theorem extend_clock (a : IsSelfAdjoint A) (d : DenseRange A) :
    ∃ B : ℝ → H →L[ℂ] H, ∀ t v, B t (A v) = cfc (clock t) A v := by
  choose B _ h using fun t => extend A.toLinearMap (cfc (clock t) A).toLinearMap d
    (fun v => (clock_cfc_norm a t v).le)
  exact ⟨B,h⟩

theorem extend_clock_norm (a : IsSelfAdjoint A) (d : DenseRange A)
    (h : ∀ t v, B t (A v) = cfc (clock t) A v) (t : ℝ) (v : H) :
    ‖B t v‖ = ‖v‖ := by
  refine d.induction_on (p := fun x => ‖B t x‖ = ‖x‖) v
    (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro u
  rw [h,clock_cfc_norm a]

theorem extend_clock_zero (a : IsSelfAdjoint A) (d : DenseRange A)
    (h : ∀ t v, B t (A v) = cfc (clock t) A v) (v : H) : B 0 v = v := by
  refine d.induction_on (p := fun x => B 0 x = x) v
    (isClosed_eq (B 0).continuous continuous_id) ?_
  intro u
  rw [h,show clock 0 = id from funext clock_zero,cfc_id ℂ A a.isStarNormal]

#print axioms OsReflection.extend_clock
#print axioms OsReflection.extend_clock_norm
#print axioms OsReflection.extend_clock_zero
end OsReflection
