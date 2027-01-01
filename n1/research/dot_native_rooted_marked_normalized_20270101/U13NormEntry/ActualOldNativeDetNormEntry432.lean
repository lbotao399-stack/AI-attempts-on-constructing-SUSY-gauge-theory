import ActualOldNativeDetRowNorm432
/-! A physical scalar entry is controlled by the same finite
infinity row norm; no volume factor. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Matrix
open scoped Matrix Matrix.Norms.Operator BigOperators
variable {I:Type}[Fintype I][DecidableEq I]
theorem actualOldNativeDetNormEntry432 (A:Matrix I I ℝ)(i j:I):
    |A i j|≤‖A‖:=by
  rw [Matrix.linfty_opNorm_def]
  have h1:‖A i j‖₊≤∑k:I,‖A i k‖₊:=Finset.single_le_sum (f:=fun k:I=>‖A i k‖₊) (fun _ _=>zero_le) (Finset.mem_univ j)
  have h2:(∑k:I,‖A i k‖₊)≤(Finset.univ:Finset I).sup (fun i=>∑k:I,‖A i k‖₊):=
    Finset.le_sup (f:=fun i:I=>∑k:I,‖A i k‖₊) (Finset.mem_univ i)
  simpa [Real.norm_eq_abs] using NNReal.coe_le_coe.mpr (h1.trans h2)
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeDetNormEntry432
