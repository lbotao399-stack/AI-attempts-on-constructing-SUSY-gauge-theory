import XuGap.ActualMagneticBlockFlatten
namespace XuGap.ActualMagneticBlockAdjoint
noncomputable section
open scoped Matrix
open XuGap.ActualMagneticBlockFlatten
variable {J V:Type*} [Fintype J] [DecidableEq J] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
variable [CompleteSpace V]

omit [CompleteSpace V] in
theorem hilbertEntries_inner (b:OrthonormalBasis J ℂ V) (T:V →L[ℂ] V) (i j:J) :
    hilbertEntries b T i j=inner (b i) (T (b j)) := by
  have h : hilbertEntries b T i j=(b.toBasis.repr (T (b j))) i := by
    unfold hilbertEntries
    rw [RingHom.comp_apply,ContinuousLinearMap.toLinearMapRingHom_apply]
    exact LinearMap.toMatrixAlgEquiv_apply b.toBasis T.toLinearMap i j
  rw [h]
  exact b.repr_apply_apply _ _

theorem hilbertEntries_adjoint (b:OrthonormalBasis J ℂ V) (T:V →L[ℂ] V) :
    hilbertEntries b (ContinuousLinearMap.adjoint T)=(hilbertEntries b T)ᴴ := by
  ext i j
  rw [Matrix.conjTranspose_apply,hilbertEntries_inner,hilbertEntries_inner,ContinuousLinearMap.adjoint_inner_right]
  exact (inner_conj_symm _ _).symm

#print axioms hilbertEntries_inner
#print axioms hilbertEntries_adjoint

end
end XuGap.ActualMagneticBlockAdjoint
