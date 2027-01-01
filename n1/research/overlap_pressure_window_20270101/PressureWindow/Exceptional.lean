import PressureWindow.Tests

/-! Pay for an exceptional region by integrating the actual nonnegative price on its complement. The estimate charges the size of the bad set once. -/

noncomputable section

open Filter Topology Set Function
open scoped ENNReal
open MeasureTheory VacuumShare
namespace PressureWindow

open LatticeGap LatticeDag LatticeDag.Energy SlopeSelection RealSlopes FirstPeriod TrialShift
open PressureRatio SelectedVacua Recon Recon.OnePt
variable {F : CouplingFamily} {S : Disk F} {j l d K : ℕ} {C η : ℝ} {u : ℕ → ℝ}

theorem price_bad {I E : Set ℝ} [IsFiniteMeasure (volume.restrict I)]
    {f : ℝ → ℝ} {M δ : ℝ} (mi : MeasurableSet I) (m : MeasurableSet E) (s : E ⊆ I)
    (b : IntegrableOn f I) (g : (∫ x in I, f x) ≤ M)
    (p : 0 < δ) (q : ∀ x, 0 ≤ f x)
    (u : ∀ x ∈ I, x ∉ E → 1/δ ≤ f x) :
    volume.real I - δ*M ≤ volume.real E := by
  have t : I \ E ⊆ I := diff_subset
  have c : IntegrableOn (fun _ => 1/δ) I := integrable_const _
  have h := setIntegral_mono_on (c.mono_set t) (b.mono_set t)
    (mi.diff m)
    (fun x e => u x e.1 e.2)
  have v := h.trans ((setIntegral_mono_set b (.of_forall q) (.of_forall fun _ => @t _)).trans g)
  have fin : volume I ≠ ⊤ := by simpa using measure_ne_top (volume.restrict I) univ
  rw [setIntegral_const,smul_eq_mul,mul_one_div,measureReal_diff s m fin] at v
  linarith [(div_le_iff₀ p).mp v]

theorem expensive {θ δ V a p R : ℝ}
    (t : 0 < θ) (w : 0 < δ) (v : 0 < V) (h : 0 < p) (r : 1 < R)
    (tw : p ≤ a + (1-R⁻¹)*Real.exp (-(Real.log (1/δ)/θ*V)))
    (b : R*a < p) : 1/δ ≤ Real.exp (θ * -(Real.log p/V)) := by
  by_contra! l
  have y := log_ticket t w v h l
  have z := mul_le_mul_of_nonneg_left y (sub_nonneg.mpr (inv_le_one_of_one_le₀ r.le))
  have q := (lt_inv_mul_iff₀ (zero_lt_one.trans r)).mpr b
  linarith

end PressureWindow

#print axioms PressureWindow.price_bad
#print axioms PressureWindow.expensive
