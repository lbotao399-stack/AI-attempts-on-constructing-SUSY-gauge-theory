import SelectedSector.ChargeGraph

/-! Square the Hermitian sum as an operator, retaining the original
factor of two in the null generator. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1200000


variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {S : JointSpectrum H} {d e : ℝ}
variable {ι L : Type} [Group L] [TopologicalSpace L] [CompleteSpace H]
    (Z : ContinuumSector S L ι)

theorem band_chiral_product (he : 0 ≤ e) (u : WeylPair) (x : H) :
    Z.energy.core he (Z.spinBandQ e u x) = Z.coreQ u (Z.energy.core he x) ∧
    Z.energy.core he (Z.spinBandBar e u x) = Z.coreBar u (Z.energy.core he x) := by
  rw [(Z.spin_on u he x).1,(Z.spin_on u he x).2]
  have hh : Z.energy.core he (Z.energy.core he x) = Z.energy.core he x :=
    Subtype.ext (Z.energy.core_fixed he x)
  constructor
  · exact Subtype.ext ((chiral_cut Z u he _).trans (congrArg (fun w => (Z.coreQ u w:H)) hh))
  exact Subtype.ext ((antichiral_cut Z u he _).trans (congrArg (fun w => (Z.coreBar u w:H)) hh))

theorem core_square (u : WeylPair) :
    (hermitian Z u).act * (hermitian Z u).act =
      Z.coreQ u * Z.coreBar u + Z.coreBar u * Z.coreQ u := by
  have h : Z.coreQ u * Z.coreQ u = 0 := homogeneous_zero _ Z.fields.susy.qq _
  have k : Z.coreBar u * Z.coreBar u = 0 := homogeneous_zero _ Z.fields.susy.bb _
  simp only [hermitian,mul_add,add_mul,h,k,zero_add,add_zero,add_comm]

theorem cut_square (u : WeylPair) (he : 0 ≤ e) (x : H) :
    ((hermitian Z u).act ((hermitian Z u).act (Z.energy.core he x)):H) =
      (2:ℂ) • S.rayMoment e u x := by
  have h := congrArg (fun B : H →L[ℂ] H => B x) (Z.spin_bracket u he)
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.mul_apply,
    ContinuousLinearMap.smul_apply] at h
  rw [(Z.spin_on u he (Z.spinBandBar e u x)).1,(Z.spin_on u he (Z.spinBandQ e u x)).2,
    (band_chiral_product Z he u x).1,(band_chiral_product Z he u x).2] at h
  rw [←Module.End.mul_apply,core_square]
  exact h

theorem square_cut_forward (u : WeylPair) {x y z : H}
    (h : ((hermitian Z u).closure S.resolution.dense).Rel x y)
    (k : ((hermitian Z u).closure S.resolution.dense).Rel y z) (he : 0 ≤ e) :
    (2:ℂ) • S.rayMoment e u x = S.cut e z := by
  have heq : (hermitian Z u).act (Z.energy.core he x) = Z.energy.core he y :=
    Subtype.ext (graph_cut Z.energy (hermitian Z u) (fun h => real_charge_cut Z h u) h he)
  rw [←cut_square Z u he,heq]
  exact graph_cut Z.energy (hermitian Z u) (fun h => real_charge_cut Z h u) k he

#print axioms XuGap.SelectedSector.band_chiral_product
#print axioms XuGap.SelectedSector.core_square
#print axioms XuGap.SelectedSector.cut_square
#print axioms XuGap.SelectedSector.square_cut_forward
end XuGap.SelectedSector
