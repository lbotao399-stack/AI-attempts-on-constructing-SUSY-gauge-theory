import UnitFields

/-!
# Translated full-output columns

The adjoint is taken on the common domain before the incoming
projection. Strong continuity suffices for the unrestricted output.
-/
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
namespace EnergyUnits
open Continuum

set_option maxHeartbeats 1150000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 5200

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Sector D} {m : Motion s}
    {r c e : ℝ}
local notation "OpH" => H →L[ℂ] H

def shifted (m : Motion s) (x : Spacetime) (B : Ops D) :=
  m.implementer (-x) * B * m.implementer x

theorem shifted_form (m : Motion s) (x : Spacetime) (B : Ops D) (u v : D) :
    ⟪u,(shifted m x B).act v⟫_ℂ = ⟪m.move x u,B.act (m.move x v)⟫_ℂ := by
  change ⟪(u:H),m.U (-x) (B.act (m.move x v))⟫_ℂ = _
  rw [← m.unitary x,ContinuousLinearMap.adjoint_inner_right]
  rfl

theorem shifted_product (m : Motion s) (x : Spacetime) (A B : Ops D) :
    shifted m x (A*B) = shifted m x A * shifted m x B := by
  have id : m.implementer x * m.implementer (-x) = 1 := by
    apply Subtype.ext
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    change (m.U x * m.U (-x)) v = v
    rw [← m.add,add_neg_cancel,m.zero,ContinuousLinearMap.one_apply]
  unfold shifted
  rw [← mul_assoc (m.implementer (-x)*A*m.implementer x),
    ← mul_assoc (m.implementer (-x)*A*m.implementer x),
    mul_assoc _ (m.implementer x),id,mul_one]
  simp only [mul_assoc]

theorem shifted_dagger (m : Motion s) (x : Spacetime) (B : Ops D) :
    (shifted m x B).dagger = shifted m x B.dagger := by
  apply Subtype.ext
  apply (shifted m x B).pair.unique
  intro u v
  rw [← inner_conj_symm,shifted_form,inner_conj_symm,B.pair]
  exact (shifted_form m x B.dagger u v).symm

theorem line_shift (g : Generators m) (pos : ∀ u : D, 0 ≤ (⟪u,s.energy u⟫_ℂ).re)
    (A : Point s) (x y : Spacetime) (f : TimeTest) {B C : Ops D}
    (hb : B.act = (Chart.line x).smear g pos A f)
    (hc : C.act = (Chart.line (x+y)).smear g pos A f) :
    shifted m y B = C := by
  apply Subtype.ext
  apply LinearMap.ext
  intro v
  apply ext_inner_left ℂ
  intro u
  change ⟪u,(shifted m y B).act v⟫_ℂ = ⟪u,C.act v⟫_ℂ
  rw [shifted_form,hb,hc,Chart.weak,Chart.weak]
  apply integral_congr_ae
  filter_upwards with t
  have h (z : D) : m.move ((Chart.line x).eval t) (m.move y z) =
      m.move ((Chart.line (x+y)).eval t) z := by
    apply Subtype.ext
    change (m.U (x+t • basis 0) * m.U y) z = m.U (x+y+t • basis 0) z
    rw [← m.add,add_right_comm]
  rw [h,h]

theorem joint_motion (m : Motion s) {W : Spacetime → H} (hw : Continuous W) :
    Continuous (fun x => m.U (-x) (W x)) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have b := tendsto_iff_norm_sub_tendsto_zero.mp (hw.tendsto z)
  have d := tendsto_iff_norm_sub_tendsto_zero.mp
    (((m.strong (W z)).comp continuous_neg).tendsto z)
  have h := b.add d
  rw [zero_add] at h
  refine squeeze_zero (fun _ => norm_nonneg _) (fun x => ?_) h
  change ‖m.U (-x) (W x)-m.U (-z) (W z)‖ ≤
    ‖W x - W z‖ + ‖m.U (-x) (W z) - m.U (-z) (W z)‖
  refine (norm_sub_le_norm_sub_add_norm_sub _ (m.U (-x) (W z)) _).trans_eq ?_
  rw [← map_sub,m.unit_norm]

theorem column_continuous (m : Motion s) (B : Ops D) (v : H) :
    Continuous (fun x => s.right zero_le_one (shifted m x B) v) := by
  have h (x) : s.right zero_le_one (shifted m x B) v =
      m.U (-x) (s.right zero_le_one B ((m.tr 1).R x v)) := by
    change m.U (-x) (B.act (m.move x (s.cut.core zero_le_one v))) =
      m.U (-x) (B.act (s.cut.core zero_le_one ((m.tr 1).R x v)))
    rw [show s.cut.core zero_le_one ((m.tr 1).R x v) = m.move x (s.cut.core zero_le_one v)
      from Subtype.ext (m.right _ zero_lt_one x v)]
  simp_rw [h]
  exact joint_motion m ((s.right zero_le_one B).continuous.comp
    ((m.tr 1).diffR.continuous.clm_apply continuous_const))

#print axioms XuGap.EnergyUnits.shifted_form
#print axioms XuGap.EnergyUnits.shifted_product
#print axioms XuGap.EnergyUnits.shifted_dagger
#print axioms XuGap.EnergyUnits.line_shift
#print axioms XuGap.EnergyUnits.joint_motion
#print axioms XuGap.EnergyUnits.column_continuous
end EnergyUnits
end XuGap
