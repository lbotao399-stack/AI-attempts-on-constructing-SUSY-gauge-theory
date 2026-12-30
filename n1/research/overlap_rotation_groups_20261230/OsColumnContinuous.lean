import OsColumn

/-!
# The two coordinate maps are continuous on the full open parameter space
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate NNReal
open GoT
namespace OsReflection


theorem open_available : IsOpen available := by
  change IsOpen ({z : ℂ × ℂ × ℂ | z.1 ≠ 0} ∪ {z | z.2.1 ≠ 0})
  exact (isOpen_ne_fun continuous_fst continuous_const).union
    (isOpen_ne_fun (continuous_fst.comp continuous_snd) continuous_const)

theorem continuous_encode : Continuous encode := by
  have c : Continuous (fun A : SL2 => A.val) := continuous_subtype_val
  have a (i j) := c.matrix_elem i j
  exact ((a 0 0).prodMk ((a 1 0).prodMk
    (((a 0 0).star.mul (a 0 1)).add ((a 1 0).star.mul (a 1 1))))).subtype_mk _

theorem continuous_complete : Continuous completeColumn := by
  have a : Continuous (fun z : available => z.val.1) := continuous_fst.comp continuous_subtype_val
  have r : Continuous (fun z : available => z.val.2) := continuous_snd.comp continuous_subtype_val
  have c := continuous_fst.comp r
  have q := continuous_snd.comp r
  have d : Continuous (fun z : available => columnNorm z.val.1 z.val.2.1) :=
    (a.mul a.star).add (c.mul c.star)
  have p (z : available) : columnNorm z.val.1 z.val.2.1 ≠ 0 := column_norm_ne z.property
  apply continuous_induced_rng.mpr
  apply continuous_matrix
  intro i j
  fin_cases i <;> fin_cases j
  · exact a
  · exact ((a.mul q).sub c.star).div d p
  · exact c
  · exact ((c.mul q).add a.star).div d p

#print axioms OsReflection.open_available
#print axioms OsReflection.continuous_encode
#print axioms OsReflection.continuous_complete
end OsReflection
