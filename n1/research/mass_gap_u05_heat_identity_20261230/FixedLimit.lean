import ThermalWords.Corrected

/-! Fixed-lattice, all-source convergence after undoing the heat weight inside the gauge integral. -/
noncomputable section
namespace ThermalWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01
open LatticeGap hiding Good
open LatticeDag.Ordered LatticeDag.Exchange LatticeDag.Compact
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
variable {n : ℕ} [NeZero n] {P Q : Config n → Obs n} {B C : ℝ}
open XuGap.ActualU2GaugeMass XuGap.ActualU1GaugeContinuityU01
open TwistedVacuum PairedWords
variable {u m β : ℝ} {U : Config n}

theorem heat_error (he : Even n) (g : P ∈ Good n) (p : Size P B)
    (β : ℝ) (hu : 0 ≤ u) (hm : |m| ≤ 1) (h : m < 1) :
    ‖linkRead β (corrected P u m) - linkRead β (sharpValue P m)‖ ≤
      gaugeMass n β * (B * (|1-m| * Real.exp (-u))) := by
  rw [corrected_eq he h]
  exact integration_error g p β hu hm

theorem heat_limit (he : Even n) (g : P ∈ Good n)
    (β : ℝ) (hm : |m| ≤ 1) (h : m < 1) :
    Tendsto (fun u => linkRead β (corrected P u m)) atTop
      (𝓝 (linkRead β (sharpValue P m))) := by
  obtain ⟨B,p⟩ := good_size g
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    ((eventually_ge_atTop 0).mono fun _ hu => heat_error he g p β hu hm h)
  simpa only [mul_zero] using (((Real.tendsto_exp_neg_atTop_nhds_zero.const_mul
    |1-m|).const_mul B).const_mul (gaugeMass n β))

theorem recover_original (he : Even n) (g : P ∈ Good n) (β : ℝ) :
    Tendsto (fun u : ℝ => ∫ U, (gaugeDensity β U:ℂ) *
      (prepared (readObs (bitFermions occupation) true (P U)) (wilsonH U) u 0 /
        (scalar U u:ℂ)) ∂linkMeasure n) atTop (𝓝 (originalRead β P)) := by
  simpa only [linkRead,corrected,adjusted_zero,sharpValue,originalRead] using
    heat_limit he g β (m:=0) (by norm_num) (by norm_num)

#print axioms ThermalWords.heat_error
#print axioms ThermalWords.heat_limit
#print axioms ThermalWords.recover_original

end ThermalWords
end
