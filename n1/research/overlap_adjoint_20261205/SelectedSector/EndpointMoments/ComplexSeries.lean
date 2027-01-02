import SelectedSector.PlaquetteTilt
import SelectedSector.ExponentialTail

/-! The same real coefficients control the holomorphic displacement.
Only the support bound uses the lattice volume. Complex phases
are retained in the entire finite sum. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped BigOperators ComplexConjugate
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000

open LatticeGap LatticeDag.Energy ActualFiniteSU2OverlapU01 Recon.Partition
open ActualU1GaugeAdmissionU01 ActualU1GaugeContinuityU01

variable {n K : ℕ} (p : PlaquetteLaw n)

def PlaquetteLaw.seriesAt (K : ℕ) (t : ℂ) : ℂ :=
  ∑ k ∈ Finset.range K, t^k / k.factorial * (p.moment k : ℂ)

theorem PlaquetteLaw.complex_integrable (f : ℝ → ℂ) (c : Continuous f) :
    Integrable (fun U => f (p.X U) * (p.w U:ℂ)) (linkMeasure n) := by
  letI : IsFiniteMeasure (linkMeasure n) := by unfold linkMeasure; infer_instance
  exact ((c.comp p.polynomial).mul
    (Complex.continuous_ofReal.comp p.density)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

theorem PlaquetteLaw.seriesAt_eq (K : ℕ) (t : ℂ) :
    p.seriesAt K t = ∫ U, (∑ k ∈ Finset.range K, (t*p.X U)^k / k.factorial) *
      (p.w U:ℂ) ∂linkMeasure n := by
  simp only [seriesAt,Finset.sum_mul]
  rw [integral_finset_sum _ (fun k _ => p.complex_integrable
    (fun x => (t*x)^k/k.factorial) (by fun_prop))]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [moment,←integral_complex_ofReal,←integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun U => ?_)
  dsimp only
  push_cast
  rw [mul_pow]
  ring

theorem PlaquetteLaw.series_error {T : ℝ} {t : ℂ} (ht : ‖t‖ ≤ T) (K : ℕ) :
    (2:ℝ)^K * ‖p.tilt t - p.seriesAt K t‖ ≤
      Real.exp (2*T*((n:ℝ)^4/4800)) * p.moment 0 := by
  have expInt := p.complex_integrable (fun x => Complex.exp (t*x)) (by fun_prop)
  have finInt := p.complex_integrable
    (fun x => ∑ k ∈ Finset.range K, (t*x)^k / k.factorial)
      (continuous_finset_sum _ fun _ _ => by fun_prop)
  have base : Integrable p.w (linkMeasure n) := by
    simpa only [one_mul] using p.integral (fun _ => 1) continuous_const
  rw [p.seriesAt_eq,tilt,←integral_sub expInt finInt,p.moment_zero,←integral_const_mul,
    ←show ‖(2:ℂ)^K‖ = (2:ℝ)^K by rw [norm_pow,Complex.norm_ofNat],
    ←norm_mul,←integral_const_mul]
  refine norm_integral_le_of_norm_le (base.const_mul _) (Eventually.of_forall fun U => ?_)
  dsimp only
  rw [←sub_mul,←mul_assoc,norm_mul,norm_mul,norm_pow,Complex.norm_ofNat,Complex.norm_real,
    Real.norm_of_nonneg (p.positive U)]
  by_cases h : p.w U = 0
  · simp [h]
  · obtain ⟨hx,hd⟩ := p.range U h
    refine mul_le_mul_of_nonneg_right ((exponential_tail _ K).trans ?_) (p.positive U)
    rw [Real.exp_le_exp,norm_mul,Complex.norm_real,Real.norm_of_nonneg hx,mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul ht hd hx ((norm_nonneg _).trans ht))
      (by norm_num)

theorem PlaquetteLaw.controlled_error {T A : ℝ} {t a : ℂ} (ht : ‖t‖ ≤ T) (ha : ‖a‖ ≤ A)
    (cut : A * (Real.exp (2*T*((n:ℝ)^4/4800)) * p.moment 0) ≤ (2:ℝ)^K) :
    ‖a*p.tilt t - a*p.seriesAt K t‖ ≤ 1 := by
  rw [←mul_sub,norm_mul]
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < 2^K)
  rw [mul_one,mul_left_comm]
  exact (mul_le_mul ha (p.series_error ht K) (by positivity)
    ((norm_nonneg _).trans ha)).trans cut

#print axioms XuGap.SelectedSector.PlaquetteLaw.seriesAt
#print axioms XuGap.SelectedSector.PlaquetteLaw.complex_integrable
#print axioms XuGap.SelectedSector.PlaquetteLaw.seriesAt_eq
#print axioms XuGap.SelectedSector.PlaquetteLaw.series_error
#print axioms XuGap.SelectedSector.PlaquetteLaw.controlled_error
end XuGap.SelectedSector
