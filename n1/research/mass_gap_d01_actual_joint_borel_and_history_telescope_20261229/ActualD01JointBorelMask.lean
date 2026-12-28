import XuGap.ActualD01RationalMatrixMask
import Mathlib.Topology.Instances.Matrix
namespace XuGap.ActualD01JointBorelMask
noncomputable section
open scoped Matrix ComplexOrder Matrix.L2OpNorm Topology BigOperators
open Filter MeasureTheory ActualFiniteSU2OverlapU01
open ActualD01CollarEnergyExtension ActualD01RationalMatrixMask
variable {n:ℕ} [NeZero n]
/-- Canonical Borel space of the finite native matrix topology. This is not a
measurable choice of eigenvectors. -/
instance actualOpMeasurable (n:ℕ):MeasurableSpace (Op n):=borel _
instance actualOpBorel (n:ℕ):BorelSpace (Op n):=⟨rfl⟩
/-- Joint parameter t>0 (squared cutoff). The original gauge configuration remains unchanged. -/
abbrev PositiveThreshold:Type:=Set.Ioi (0:ℝ)
def denominatorOnConfig (m:ℕ) (x:Config n×PositiveThreshold):Op n:=
  rationalDenominator (energyExtension x.1) x.2.val m
theorem denominator_on_config_continuous (m:ℕ):Continuous (denominatorOnConfig (n:=n) m) := by
  unfold denominatorOnConfig rationalDenominator
  have ha:Continuous (fun x:Config n×PositiveThreshold=>energyExtension x.1):=
    energy_extension_continuous.comp continuous_fst
  have ht:Continuous (fun x:Config n×PositiveThreshold=>x.2.val):=continuous_subtype_val.comp continuous_snd
  exact (ha.pow _).add ((Complex.continuous_ofReal.comp (ht.pow _)).smul continuous_const)
theorem denominator_on_config_inv_continuous (m:ℕ):
    Continuous (fun x:Config n×PositiveThreshold=>(denominatorOnConfig m x)⁻¹) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  have hd:(denominatorOnConfig m x).det≠0:=
    denominator_det_nonzero _ (energy_extension_psd x.1) _ x.2.property m
  have hi:ContinuousAt Ring.inverse (denominatorOnConfig m x).det:=by
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ hd
  exact (continuousAt_matrix_inv _ hi).comp (denominator_on_config_continuous m).continuousAt
theorem rational_on_config_continuous (m:ℕ):
    Continuous (fun x:Config n×PositiveThreshold=>rationalMatrix (energyExtension x.1) x.2.val m) := by
  have ha:Continuous (fun x:Config n×PositiveThreshold=>energyExtension x.1):=
    energy_extension_continuous.comp continuous_fst
  exact (ha.pow _).mul (denominator_on_config_inv_continuous m)
theorem high_approx_on_config_continuous (m:ℕ):
    Continuous (fun x:Config n×PositiveThreshold=>highApprox (energyExtension x.1) x.2.val m) := by
  unfold highApprox
  exact (continuous_const.smul ((rational_on_config_continuous m).pow _)).sub (rational_on_config_continuous m)
theorem equal_approx_on_config_continuous (m:ℕ):
    Continuous (fun x:Config n×PositiveThreshold=>equalApprox (energyExtension x.1) x.2.val m) := by
  unfold equalApprox
  exact continuous_const.smul ((rational_on_config_continuous m).mul
    (continuous_const.sub (rational_on_config_continuous m)))
/-- Joint Borel exact strict high mask on the same continuous collar extension. No measurable frame. -/
theorem strict_high_joint_borel :
    Measurable (fun x:Config n×PositiveThreshold=>extensionMask x.1 (fun lam=>decide (x.2.val<lam))) := by
  apply measurable_of_tendsto_metrizable
    (fun m=>(high_approx_on_config_continuous (n:=n) m).measurable)
  exact tendsto_pi_nhds.2 (fun x=>high_approx_limit _ (energy_extension_psd x.1) _ x.2.property)
/-- Joint Borel exact equal positive height t, including eigenvalue multiplicity. -/
theorem equal_height_joint_borel :
    Measurable (fun x:Config n×PositiveThreshold=>extensionMask x.1 (fun lam=>decide (lam=x.2.val))) := by
  apply measurable_of_tendsto_metrizable
    (fun m=>(equal_approx_on_config_continuous (n:=n) m).measurable)
  exact tendsto_pi_nhds.2 (fun x=>equal_approx_limit _ (energy_extension_psd x.1) _ x.2.property)
#print axioms denominator_on_config_continuous
#print axioms denominator_on_config_inv_continuous
#print axioms rational_on_config_continuous
#print axioms high_approx_on_config_continuous
#print axioms equal_approx_on_config_continuous
#print axioms strict_high_joint_borel
#print axioms equal_height_joint_borel
end
end XuGap.ActualD01JointBorelMask
