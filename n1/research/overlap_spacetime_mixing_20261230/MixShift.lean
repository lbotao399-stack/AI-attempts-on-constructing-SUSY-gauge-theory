import MixLocal
import GoT.Lib.Terms

/-!
# Translation on smooth vectors agrees with the basic representation
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
namespace SpacetimeMixing
variable {T : Theory} {ι : Type} {F : Filter ι} {X : ι → E4}

theorem shifted_eq (T : Theory) (A : Module.End ℂ T.U.smooth) (x : E4) (v : T.U.smooth) :
    shifted T A x v = T.U.move x (A (T.U.move (-x) v)) := rfl

#print axioms SpacetimeMixing.shifted_eq
end SpacetimeMixing
