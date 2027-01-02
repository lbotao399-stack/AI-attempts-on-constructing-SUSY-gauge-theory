import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.Real.Basic
/-! Finite principal inverse read is independent of the (subsingleton)
finite enumeration and decidability instances on the same exact index
subtype. Avoids costly reduction of real adjugate at physical windows. -/
namespace Step17Source.Occupied.Marked
open Matrix
noncomputable section
variable {P:Type}
theorem actualOldNativeInverseDiagInstanceIrrel432(f f':Fintype P)(d d':DecidableEq P)(A:Matrix P P ℝ)(q:P):
    (@Inv.inv (Matrix P P ℝ) (@Matrix.inv P ℝ f d inferInstance) A) q q=
      (@Inv.inv (Matrix P P ℝ) (@Matrix.inv P ℝ f' d' inferInstance) A) q q:=by
  cases Subsingleton.elim f f'
  cases Subsingleton.elim d d'
  rfl
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeInverseDiagInstanceIrrel432
