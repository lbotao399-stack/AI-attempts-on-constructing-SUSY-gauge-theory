import OsDenseTime
import OsClockExtend
import OsClockFixed
import OsClockGroup
import OsClockStrong
import OsClockMerge

/-!
# Real-time unitaries from the heat semigroup, including all fixed vectors and the commutant
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate NNReal
open GoT
namespace OsReflection


theorem time_evolution : RealClaim := by
  intro H _ _ _ P r
  have a := heat_self r 1
  have d := heat_dense r
  obtain ⟨B,h⟩ := extend_clock a d
  have n := extend_clock_norm a d h
  have z := extend_clock_zero a d h
  have l := extend_clock_add a d h
  let j t : H →ₗᵢ[ℂ] H := ⟨(B t).toLinearMap,n t⟩
  have sur (t : ℝ) : Function.Surjective (j t) := by
    intro v
    refine ⟨B (-t) v,?_⟩
    change B t (B (-t) v) = v
    rw [← l,add_neg_cancel,z]
  let U t := LinearIsometryEquiv.ofSurjective (j t) (sur t)
  refine ⟨U, heat_injective r,d,z,l,extend_clock_strong a d h n,h,?_,
    extend_clock_commute a d h⟩
  intro v hv t
  change B t v = v
  exact (congrArg (B t) hv.symm).trans ((h t v).trans (fixed_clock a hv t))

#print axioms OsReflection.time_evolution
end OsReflection
