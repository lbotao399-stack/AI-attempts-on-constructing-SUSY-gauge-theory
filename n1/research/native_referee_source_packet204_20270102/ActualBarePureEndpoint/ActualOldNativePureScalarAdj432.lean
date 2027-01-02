import ActualOldNativePureScalarShape432
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01
open scoped BigOperators Matrix
noncomputable section
set_option quotPrecheck false
variable {I J Read:Type}
namespace ActualOldNativePureScalarShape432
theorem adj {A B:ActualCountableColorPath I J Read}
    {h:ActualOldNativeFixedCountableShape432 A B}{g:I→SU2}{f:J→SU2}
    (ha:ActualOldNativePureScalarShape432 h g f):
    ActualOldNativePureScalarShape432 h.adj f g:=by
  intro j i p
  obtain ⟨a,ha1,ha2⟩:=ha i j p
  refine ⟨star a,?_,?_⟩
  · change (A.coeff i j p)ᴴ=_
    rw [ha1,Matrix.conjTranspose_smul]
    change star a • star (adMatrix (g i * (f j)⁻¹)) = _
    rw [←adjoint_inverse]
    congr 2
    group
  · change (B.coeff i j (h.shape i j p))ᴴ=_
    rw [ha2,Matrix.conjTranspose_smul,Matrix.conjTranspose_one]
end ActualOldNativePureScalarShape432
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.ActualOldNativePureScalarShape432.adj
