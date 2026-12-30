import ThermalWords.Endpoints
import ThermalWords.FixedLimit
import LatticeGap.Root

/-! Variation of the normalized reading along the path. A genuine integral of the absolute covariance controls the difference. -/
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
variable {L : Config n → ℝ} {f g : Config n → ℂ} {β' t : ℝ}

def variation (β β' u m : ℝ) (P : Config n → Obs n) :=
  ∫ s in (0:ℝ)..1, ‖responseAt β β' u m P s‖

theorem response_cont (he : Even n) (p : P ∈ Good n) (β β' u : ℝ) (hm : 0 ≤ m) (h1 : m ≤ 1) :
    Continuous (responseAt β β' u m P) :=
  let l := change_continuous n β β' u
  cov_cont l (soft_continuous p _ _) (empty_continuous n u m) (path_ne he hm h1 β u l)

theorem tilt_error (he : Even n) (p : P ∈ Good n) (β β' u : ℝ) (hm : 0 ≤ m) (h1 : m ≤ 1) :
    ‖thermalMean β' u m P - softMean β u m P‖ ≤ variation β β' u m P := by
  rw [← between he p β β' u hm h1]
  exact intervalIntegral.norm_integral_le_integral_norm zero_le_one

theorem sharp_one (n : ℕ) [NeZero n] (β m : ℝ) :
    linkRead β (sharpValue (1:Config n → Obs n) m) = denominator (n:=n) β m := by
  simp only [linkRead,sharpValue,Pi.one_apply,berezin_one,denominator]

theorem soft_sub (he : Even n) (P : Config n → Obs n) (β u : ℝ) (hm : 0 ≤ m) (h1 : m ≤ 1) :
    linkRead β (emptyValue n u m) * softMean β u m P = linkRead β (softValue P u m) := by
  obtain ⟨x,hx,e⟩ := corrected_positive he β u hm h1
  have q : linkRead β (emptyValue n u m) ≠ 0 :=
    e.symm ▸ Complex.ofReal_ne_zero.mpr hx.ne'
  exact mul_div_cancel₀ _ q

#print axioms ThermalWords.variation
#print axioms ThermalWords.response_cont
#print axioms ThermalWords.tilt_error
#print axioms ThermalWords.sharp_one
#print axioms ThermalWords.soft_sub

end ThermalWords
end
