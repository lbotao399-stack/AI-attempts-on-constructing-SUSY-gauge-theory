import ThermalWords.SoftRead
import ThermalWords.ExactReading
import PairedWords.WordHeat
import PairedWords.CommonInsertion

/-! Each link configuration uses its own positive square root. The source is unchanged at zero mass. -/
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
open XuGap.ActualU1AdmittedPolarityU01 XuGap.ActualU2SpinReality

def adjusted (m : ℝ) (P : Obs n) :=
  polynomial (mixed (bitFermions (occupation (n:=n))) (root m)) P

def corrected (P : Config n → Obs n) (u m : ℝ) (U : Config n) :=
  prepared (adjusted m (P U)) (wilsonH U) u m / (scalar U u:ℂ)

theorem measured_exact (he : Even n) (hm : m < 1) (P : Obs n) (U : Config n) (u : ℝ) :
    prepared (adjusted m P) (wilsonH U) u m =
      berezinOf (charge * withMass (smooth U u) m) P * (scalar U u:ℂ) := by
  rw [prepared_loaded]
  exact heat_all (bitFermions occupation) (actual_wilson_hermitian U) (bit_filled _)
    (occupied n) (vacuum_corner occupation) (wilson_H_J_bilinear U) he hm
    (root_ne hm) (root_sq hm) u P

omit [NeZero n] in
theorem adjusted_zero (P : Obs n) :
    adjusted 0 P = readObs (bitFermions occupation) true P := by
  have t : mixed (bitFermions (occupation (n:=n))) (root 0) =
      col (bitFermions occupation) true := funext fun i => by simp [mixed,surplus,root]
  rw [adjusted,t]
  rfl

theorem corrected_eq (he : Even n) (hm : m < 1) (P : Config n → Obs n) (u : ℝ) :
    corrected P u m = softValue P u m := by
  funext U
  rw [corrected,measured_exact he hm,mul_div_cancel_right₀ _
    (Complex.ofReal_ne_zero.mpr (scalar_pos U u).ne')]
  rfl

theorem heat_eq (he : Even n) (P : Config n → Obs n) (β u : ℝ) :
    heatRead β u 0 P =
      linkRead β (fun U => softValue P u 0 U * (scalar U u:ℂ)) := by
  have e (U : Config n) := measured_exact he (show (0:ℝ) < 1 by norm_num) (P U) U u
  simp only [adjusted_zero] at e
  simp only [heatRead,linkRead,e,softValue,Tested]

#print axioms ThermalWords.adjusted
#print axioms ThermalWords.corrected
#print axioms ThermalWords.measured_exact
#print axioms ThermalWords.adjusted_zero
#print axioms ThermalWords.corrected_eq
#print axioms ThermalWords.heat_eq

end ThermalWords
end
