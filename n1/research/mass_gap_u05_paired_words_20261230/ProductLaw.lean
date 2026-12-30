import PairedWords.LinkNoise

/-! On the full output lattice, right Haar invariance removes every predictor without changing the law of any other bond. -/
noncomputable section
namespace PairedWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeContinuityU01
open XuGap.ActualU1GaugeAdmissionU01 TwistedVacuum
variable {n : ℕ} {β γ κ : ℝ}

def noiseLink (b : ℝ) (u g : SU2) :=
  kernelWeight b (g * u⁻¹) / noiseNormal b

theorem unit_link (b : ℝ) (u : SU2) : ∫ g, noiseLink b u g ∂gaugeHaar = 1 := by
  letI := TwistedVacuum.rightHaar
  unfold noiseLink
  rw [integral_div,integral_mul_right_eq_self]
  exact div_self (normal_pos _).ne'

def noise (b : ℝ) (Q U : Config n) :=
  ∏ j : Link n, noiseLink b (Q j) (U j)

theorem noise_cont (b : ℝ) :
    Continuous (fun X : Config n × Config n => noise b X.1 X.2) := by
  refine continuous_finset_prod _ fun j _ => Continuous.div_const ?_ _
  exact (kernel_cont b).comp (((continuous_apply j).comp continuous_snd).mul
    ((continuous_apply j).comp continuous_fst).inv)

theorem noise_unit (b : ℝ) (Q : Config n) : ∫ U, noise b Q U ∂linkMeasure n = 1 := by
  letI : MeasureSpace SU2 := ⟨gaugeHaar⟩
  haveI : SigmaFinite (MeasureTheory.volume : Measure SU2) := inferInstanceAs (SigmaFinite gaugeHaar)
  have h := integral_fintype_prod_eq_prod (Link n) (E := fun _ => SU2)
    (fun j => noiseLink b (Q j))
  change (∫ U, noise b Q U ∂linkMeasure n) =
    ∏ j, ∫ g, noiseLink b (Q j) g ∂gaugeHaar at h
  simpa only [unit_link,Finset.prod_const_one] using h

theorem noise_density (b : ℝ) (Q : Config n) :
    Density (linkMeasure n) (noise b Q) := by
  have h : Continuous (noise b Q) := by
    change Continuous (fun U : Config n => ∏ j : Link n, noiseLink b (Q j) (U j))
    refine continuous_finset_prod _ fun j _ => Continuous.div_const ?_ _
    exact (kernel_cont b).comp ((continuous_apply j).mul continuous_const)
  haveI : IsFiniteMeasure (linkMeasure n) := by unfold linkMeasure; infer_instance
  refine ⟨fun U => ?_,h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _),
    noise_unit b Q⟩
  apply Finset.prod_nonneg
  intro j _
  exact div_nonneg (Real.exp_pos _).le (normal_pos b).le

#print axioms PairedWords.noiseLink
#print axioms PairedWords.unit_link
#print axioms PairedWords.noise
#print axioms PairedWords.noise_cont
#print axioms PairedWords.noise_unit
#print axioms PairedWords.noise_density

end PairedWords
end
