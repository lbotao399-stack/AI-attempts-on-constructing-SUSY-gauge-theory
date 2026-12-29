import XuGap.ActualGroundUnitaryExtension
noncomputable section
open Set
namespace XuGap
variable {H ι:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {S:JointSpectrum H} {F:ContinuumFields S.resolution ι}
  (Z:H→L[ℂ]H)
  (hZ:ContinuousLinearMap.adjoint Z*Z=S.cut 0)
  (hComm:∀ l:List (ActualGroundAtom F),Commute Z (actualGroundAtomCorner l))
  (hDense:Dense (↑(F.generated.map S.resolution.smooth.subtype):Set H))
  (hGround:S.cut 0 F.vacuum=F.vacuum)

/-- The true extension preserves the norm on every vector, not only a
chosen finite spectral truncation. -/
theorem actualGroundUnitaryExtend_norm (v:H):
    ‖actualGroundUnitaryExtend Z hZ hComm hDense hGround v‖=‖v‖:=by
  have h: (fun v:H=>‖actualGroundUnitaryExtend Z hZ hComm hDense hGround v‖)=fun v:H=>‖v‖:=by
    apply Continuous.ext_on (actualGroundEval_dense F hDense hGround)
      (continuous_norm.comp (actualGroundUnitaryExtend Z hZ hComm hDense hGround).continuous)
      continuous_norm
    rintro _ ⟨c,rfl⟩
    change ‖actualGroundUnitaryExtend Z hZ hComm hDense hGround (actualGroundEval (F:=F) (F.vacuum:H) c)‖ = _
    rw [actualGroundUnitaryExtend_eval,actualGroundUnitary_evalNorm Z hZ hComm]
  exact congrFun h v

theorem actualGroundUnitaryExtend_isometry:
    Isometry (actualGroundUnitaryExtend Z hZ hComm hDense hGround):=by
  apply Isometry.of_dist_eq
  intro x y
  rw [dist_eq_norm,dist_eq_norm,←map_sub]
  exact actualGroundUnitaryExtend_norm Z hZ hComm hDense hGround (x-y)

#print axioms XuGap.actualGroundUnitaryExtend_norm
#print axioms XuGap.actualGroundUnitaryExtend_isometry
end XuGap
