import WilsonPatch.WilsonEnergy

/-!
# Finite energy event probabilities on the unaltered periodic law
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


open XuGap.ActualFiniteSU2OverlapU01 (gaugeDensity)
open XuGap.ActualU1GaugeContinuityU01 (gaugeDensity_continuous)
variable {n : ℕ} [NeZero n]

def energy (A : Config n) := wilsonEnergy (fun _ => (1,1)) A

def probability (β : ℝ) (S : Set (Config n)) :=
  (∫ A in S, gaugeDensity β A ∂linkMeasure n) / gaugeMass β n

def plainWeight (β : ℝ) (A : Config n) := reduced (fun _ => (1,1)) β A

theorem plain_formula (β : ℝ) (A : Config n) :
    plainWeight β A = gaugeDensity β A / baseline β n := by
  rw [plainWeight,reduced,unseamed]

theorem plain_weight_pos (β : ℝ) (A : Config n) : 0 ≤ plainWeight β A := by
  rw [plain_formula]
  exact div_nonneg (ActualU2GaugeMass.gauge_density_nonnegative _ _) (baseline_pos _ _).le

theorem plain_integrable (β : ℝ) (n : ℕ) [NeZero n] :
    Integrable (plainWeight β) (linkMeasure n) := by
  letI : IsProbabilityMeasure (linkMeasure n) := by unfold linkMeasure;infer_instance
  simp_rw [show plainWeight (n:=n) β =
      fun A => gaugeDensity β A / baseline β n from funext (plain_formula _)]
  exact ((gaugeDensity_continuous _).div_const _).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem plain_mass (β : ℝ) (n : ℕ) [NeZero n] :
    (∫ A : Config n, plainWeight β A ∂linkMeasure n) = gaugeMass β n / baseline β n := by
  simp_rw [plain_formula,integral_div]
  rfl

theorem plain_share (β : ℝ) (S : Set (Config n)) :
    probability β S =
      (∫ A in S, plainWeight β A ∂linkMeasure n) / (gaugeMass β n / baseline β n) := by
  simp_rw [plain_formula,integral_div]
  rw [div_div_div_cancel_right₀ (baseline_pos _ _).ne']
  rfl

theorem tilt_share {β γ x : ℝ} (p : 0 ≤ β) (q : 0 ≤ γ)
    {S : Set (Config n)} (m : MeasurableSet S)
    (h : ∀ A ∈ S, (γ-β)*energy A ≤ x) :
    probability β S ≤ Real.exp (x + pressure β n - pressure γ n) := by
  have t : (∫ A in S, plainWeight β A ∂linkMeasure n) ≤
      ∫ A in S, Real.exp x * plainWeight γ A ∂linkMeasure n := by
    refine setIntegral_mono_on (plain_integrable β n).integrableOn
      ((plain_integrable γ n).const_mul _).integrableOn m ?_
    intro A a
    rw [plainWeight,tilt _ β γ]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (h A a)) (plain_weight_pos γ A)
  have r := setIntegral_le_integral (s:=S) (plain_integrable γ n)
    (Eventually.of_forall (plain_weight_pos γ))
  rw [integral_const_mul] at t
  have u := t.trans (mul_le_mul_of_nonneg_left r (Real.exp_pos _).le)
  rw [plain_mass] at u
  have b := div_pos (mass_pos p n) (baseline_pos β n)
  have g := div_pos (mass_pos q n) (baseline_pos γ n)
  rw [plain_share,pressure,pressure,sub_neg_eq_add,←sub_eq_add_neg,Real.exp_add,
    Real.exp_sub,Real.exp_log b,Real.exp_log g]
  refine (div_le_div_of_nonneg_right u b.le).trans_eq ?_
  ring

#print axioms XuGap.MagneticGrid.WilsonPatch.energy
#print axioms XuGap.MagneticGrid.WilsonPatch.probability
#print axioms XuGap.MagneticGrid.WilsonPatch.plainWeight
#print axioms XuGap.MagneticGrid.WilsonPatch.plain_formula
#print axioms XuGap.MagneticGrid.WilsonPatch.plain_weight_pos
#print axioms XuGap.MagneticGrid.WilsonPatch.plain_integrable
#print axioms XuGap.MagneticGrid.WilsonPatch.plain_mass
#print axioms XuGap.MagneticGrid.WilsonPatch.plain_share
#print axioms XuGap.MagneticGrid.WilsonPatch.tilt_share

end XuGap.MagneticGrid.WilsonPatch
