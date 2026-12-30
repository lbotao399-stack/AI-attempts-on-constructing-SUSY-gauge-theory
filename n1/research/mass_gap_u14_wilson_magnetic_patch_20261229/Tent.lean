import WilsonPatch.PolarPressure

/-!
# Positive continuous approximations to the link box
-/
noncomputable section
namespace XuGap.MagneticGrid.WilsonPatch
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1550000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 190000
open MeasureTheory Filter Topology
open scoped Matrix.L2OpNorm
open XuGap.ActualFiniteSU2OverlapU01 (Site Config SU2 Mat2 fundamental traceReal
  cutoffBump collar gaugeHaar linkMeasure plaquetteWeight)
open XuGap.ActualU1GaugeAdmissionU01 (fund_norm_one fundamental_chord_sq fund_inv fund_mul)
open XuGap.ActualU1GaugeContinuityU01 (fundamental_continuous cutoffBump_continuous)
open XuGap.ActualU2GaugeMass (collar_identity_positive)


variable {δ : ℝ}

def tent (δ : ℝ) (u : SU2) := min 1 (max 0 (2 - ‖(1:Mat2)-fundamental u‖/δ))

theorem tent_cont (δ : ℝ) : Continuous (tent δ) := by
  have c : Continuous (fun u => ‖(1:Mat2)-fundamental u‖) :=
    (continuous_const.sub fundamental_continuous).norm
  exact continuous_const.min (continuous_const.max (continuous_const.sub (c.div_const _)))

theorem tent_pos (δ : ℝ) (u : SU2) : 0 ≤ tent δ u := le_min zero_le_one (le_max_left _ _)

theorem tent_max (δ : ℝ) (u : SU2) : tent δ u ≤ 1 := min_le_left _ _

theorem tent_inside (p : 0 < δ) (u : SU2) (q : ‖(1:Mat2)-fundamental u‖ ≤ δ) :
    1 ≤ tent δ u := by
  have a := (div_le_one p).mpr q
  exact le_min le_rfl (le_max_of_le_right (by linarith))

theorem tent_outside (p : 0 < δ) (u : SU2) (a : 0 < tent δ u) :
    ‖(1:Mat2)-fundamental u‖ < 2*δ := by
  have h := lt_of_lt_of_le a (min_le_right _ _)
  have e : 0 < 2-‖(1:Mat2)-fundamental u‖/δ := (lt_max_iff.mp h).resolve_left (lt_irrefl _)
  exact (div_lt_iff₀ p).mp (by linarith)

def massTent (δ : ℝ) := ∫ u, tent δ u ∂gaugeHaar

theorem tent_lower (p : 0 < δ) (S : Set SU2) (e : MeasurableSet S)
    (a : ∀ u ∈ S, ‖(1:Mat2)-fundamental u‖ ≤ δ) :
    gaugeHaar.real S ≤ massTent δ := by
  have c := on_group (tent_cont δ)
  have h := setIntegral_mono_on (μ:=gaugeHaar) (f:=fun _ => (1:ℝ))
    (integrable_const _).integrableOn c.integrableOn e
    (fun u g => tent_inside p u (a u g))
  rw [setIntegral_const,smul_eq_mul,mul_one] at h
  exact h.trans (setIntegral_le_integral c (Eventually.of_forall (tent_pos δ)))

theorem tent_mass_pos (p : 0 < δ) : 0 < massTent δ := by
  have a : 1 ≤ tent δ 1 := tent_inside p _ (by
    rw [show fundamental 1 = (1:Mat2) from rfl,sub_self,norm_zero]
    exact p.le)
  exact integral_pos_of_integrable_nonneg_nonzero (tent_cont δ) (on_group (tent_cont δ))
    (tent_pos δ) (lt_of_lt_of_le zero_lt_one a).ne'

#print axioms XuGap.MagneticGrid.WilsonPatch.tent
#print axioms XuGap.MagneticGrid.WilsonPatch.tent_cont
#print axioms XuGap.MagneticGrid.WilsonPatch.tent_pos
#print axioms XuGap.MagneticGrid.WilsonPatch.tent_max
#print axioms XuGap.MagneticGrid.WilsonPatch.tent_inside
#print axioms XuGap.MagneticGrid.WilsonPatch.tent_outside
#print axioms XuGap.MagneticGrid.WilsonPatch.massTent
#print axioms XuGap.MagneticGrid.WilsonPatch.tent_lower
#print axioms XuGap.MagneticGrid.WilsonPatch.tent_mass_pos

end XuGap.MagneticGrid.WilsonPatch
