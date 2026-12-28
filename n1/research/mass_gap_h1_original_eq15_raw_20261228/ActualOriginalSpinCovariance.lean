import XuGap.ActualShiftCoreAlgebra
import XuGap.ContinuumSector
noncomputable section
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {T : JointSpectrum H} {L ι : Type*} [Group L] [TopologicalSpace L]

theorem actualOriginal_spin_covariance (X : ContinuumSector T L ι) (x : Momentum) (z : ℂ)
    (v : T.resolution.smooth) :
    X.fields.susy.spin z (T.translate x v) = T.translate x (X.fields.susy.spin z v) := by
  let Q := X.fields.susy
  have hQ (j : Fin 2) (w : T.resolution.smooth) :
      Q.Q j (T.moveCore x w)=T.moveCore x (Q.Q j w) := X.charge j x w
  have hB (j : Fin 2) (w : T.resolution.smooth) :
      Q.bar j (T.moveCore x w)=T.moveCore x (Q.bar j w) := X.chargeAdj j x w
  change Q.spin z (T.moveCore x v)=T.moveCore x (Q.spin z v)
  simp only [Superalgebra.spin,Superalgebra.spinQ,Superalgebra.spinBar,LinearMap.add_apply,
    LinearMap.smul_apply,hQ,hB,map_add,map_smul]

omit [CompleteSpace H] in
theorem actualShiftCore_symmetric (T : JointSpectrum H)
    (B : Module.End ℂ T.resolution.smooth) (hB : B.IsSymmetric) (x : Momentum) :
    (T.shiftCore x B).IsSymmetric := by
  intro u v
  change ⟪T.move x (B (T.translate (-x) u):H),(v:H)⟫_ℂ =
    ⟪(u:H),T.move x (B (T.translate (-x) v):H)⟫_ℂ
  rw [T.move_inner]
  have h := T.move_inner (-x) (u:H) (B (T.translate (-x) v):H)
  rw [neg_neg] at h
  rw [← h]
  exact hB (T.translate (-x) u) (T.translate (-x) v)

#print axioms XuGap.actualOriginal_spin_covariance
#print axioms XuGap.actualShiftCore_symmetric
end XuGap