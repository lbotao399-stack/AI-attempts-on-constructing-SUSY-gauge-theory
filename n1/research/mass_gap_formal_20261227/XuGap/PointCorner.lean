import XuGap.FieldApprox
import XuGap.PointProbe
import XuGap.ChartCharges

/-!
# Physical point and smearing on the same real energy band
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
variable {H ι L : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Group L] [TopologicalSpace L] {S : JointSpectrum H}
  (X : ContinuumSector S L ι)


variable (i : ι) {d : ℝ} {r : ℝ} (e : GapScale)

theorem ContinuumSector.point_move (hd : 0 ≤ d) :
    physicalPoint (X.fields.form i) d =
      S.moving (originOp (X.fields.form i) d) d 1 := by
  funext z
  apply ContinuousLinearMap.ext
  intro v
  apply ext_inner_left ℂ
  intro u
  rw [JointSpectrum.moving,one_smul,compressed,originOp,physicalPoint_nested _ le_rfl,
    S.transport_inner,physicalPoint_element,physicalPoint_element]
  change _ = (X.fields.form i).read 0 (X.energy.core hd (S.move (-z) u))
    (X.energy.core hd (S.move (-z) v))
  rw [X.core_translate hd,X.core_translate hd,X.read_origin]
  rfl

theorem ContinuumSector.point_continuous (hd : 0 ≤ d) :
    Continuous (physicalPoint (X.fields.form i) d) := by
  rw [X.point_move i hd]
  exact (S.moving_regular _ hd _).cont

theorem ContinuumSector.smear_corner (f : SpaceTest) (hf : HasCompactSupport ⇑f)
    (hr : 0 ≤ r) :
    (X.fields.smear i f).corner e r =
      ∫ z, f z • physicalPoint (X.fields.form i) (r*e) z := by
  have hi := (f.continuous.smul (X.point_continuous i (mul_nonneg hr e.property.1.le)
    )).integrable_of_hasCompactSupport (μ := volume) hf.smul_right
  apply ContinuousLinearMap.ext
  intro v
  apply ext_inner_left ℂ
  intro u
  rw [CoreField.corner_value,X.fields.sample i f hf,operator_inner_integral hi]
  simp only [ContinuousLinearMap.smul_apply,inner_smul_right,physicalPoint_element]

theorem ContinuumSector.bump_corner (b : ContDiffBump (0:Momentum)) (hr : 0 ≤ r) :
    (X.fields.smear i (spacetimeBump b)).corner e r =
      ∫ z, b.normed volume z • physicalPoint (X.fields.form i) (r*e) z := by
  rw [X.smear_corner i e _ (spacetimeBump_compact b) hr]
  simp_rw [← Complex.coe_smul]
  rfl

#print axioms XuGap.ContinuumSector.point_move
#print axioms XuGap.ContinuumSector.point_continuous
#print axioms XuGap.ContinuumSector.smear_corner
#print axioms XuGap.ContinuumSector.bump_corner

end XuGap
