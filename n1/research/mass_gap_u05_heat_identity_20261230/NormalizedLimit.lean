import ThermalWords.MassGram

/-! Convergence after integration and vacuum normalization, for the heat observations with the compensating weight inside each integral. -/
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
open LatticeDag.BoundsSplit LatticeDag.OneMap
variable {tr : Trajectory} {i N k : ℕ} {μ : Fin 4} {δ : ℝ}
variable {D : Notes tr} {W : Fin k → Word} {z : Constants}

def compensated (β u m : ℝ) (P : Config n → Obs n) :=
  linkRead β (corrected P u m) / linkRead β (corrected (1 : Config n → Obs n) u m)

theorem compensated_soft (he : Even n) (P : Config n → Obs n) (β u : ℝ) (h : m < 1) :
    compensated β u m P = softMean β u m P := by
  rw [compensated,corrected_eq he h,corrected_eq he h]
  rfl

theorem normalized_limit (he : Even n) (g : P ∈ Good n) (hm : |m| ≤ 1) (h : m < 1)
    (hz : denominator (n:=n) β m ≠ 0) :
    Tendsto (fun u => compensated β u m P) atTop (𝓝 (expect β m P)) := by
  have a := heat_limit he g β hm h
  have b := heat_limit he (good_one n) β hm h
  rw [sharp_one] at b
  exact a.div b hz

theorem lattice_limit (tr : Trajectory) (i : ℕ) :
    ∀ᶠ N in atTop, ∀ P : Config (tr.size i N) → Obs (tr.size i N), P ∈ Good (tr.size i N) →
      Tendsto (fun u => compensated (tr.β i N) u 0 P) atTop (𝓝 (expect (tr.β i N) 0 P)) := by
  filter_upwards [even_lattice tr i] with N he P hg
  exact normalized_limit he hg (by norm_num) (by norm_num) (denominatorA_nz tr i N)

#print axioms ThermalWords.compensated
#print axioms ThermalWords.compensated_soft
#print axioms ThermalWords.normalized_limit
#print axioms ThermalWords.lattice_limit

end ThermalWords
end
