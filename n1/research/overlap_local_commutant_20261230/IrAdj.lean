import IrTranslate
import GoT.Lib.Labels

/-!
# Transport the adjoint relation on smooth vectors
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
namespace LocalCommutant
variable {T : Theory} {ι : Type} {F : Filter ι} {X : ι → E4}

theorem move_adj (T : Theory) (x : E4) : IsAdj (translation T x) (translation T (-x)) :=
  fun v w => Move.inner_trans T.U x (v : T.H) w

theorem at_adj {A D : Module.End ℂ T.U.smooth} (e : IsAdj A D) (x : E4) :
    IsAdj (atPoint T x A) (atPoint T x D) := by
  have k := ((move_adj T x).mul e).mul (move_adj T (-x))
  rw [neg_neg,← mul_assoc] at k
  exact k

#print axioms LocalCommutant.move_adj
#print axioms LocalCommutant.at_adj
end LocalCommutant
