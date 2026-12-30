import OsSimpleClaim

/-!
# The subtype topology on the determinant-one matrix group
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate NNReal
open GoT
namespace OsReflection


theorem sl_group : IsTopologicalGroup SL2 := by
  have c : Continuous (fun A : SL2 => A.val) := continuous_subtype_val
  letI : ContinuousMul SL2 := ⟨by
    apply continuous_induced_rng.mpr
    exact (c.comp continuous_fst).mul (c.comp continuous_snd)⟩
  letI : ContinuousInv SL2 := ⟨by
    apply continuous_induced_rng.mpr
    exact c.matrix_adjugate⟩
  exact {}

#print axioms OsReflection.sl_group
end OsReflection
