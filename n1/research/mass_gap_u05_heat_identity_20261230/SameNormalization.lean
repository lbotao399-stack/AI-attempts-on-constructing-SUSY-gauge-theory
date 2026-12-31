import ThermalWords.Separated
import PairedWords.MeanCriterion

/-! The same strictly positive scalar works for all source polynomials in one comparison. -/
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

theorem even_lattice (tr : Trajectory) (i : ℕ) : ∀ᶠ N in atTop, Even (tr.size i N) := by
  filter_upwards [boxes tr i] with N h
  exact ⟨tr.size i N / 2, by rw [← two_mul,h.twice]⟩

theorem same_factor (tr : Trajectory) (i N : ℕ) (he : Even (tr.size i N)) (β' u : ℝ) :
    ∃ c : ℝ, 0 < c ∧ ∀ P : Config (tr.size i N) → Obs (tr.size i N),
      denominatorA tr i N * thermalMean β' u 0 P = (c:ℂ) * heatRead β' u 0 P := by
  obtain ⟨d,hd,h⟩ := tilted_positive he β' u (m:=0) le_rfl zero_le_one
  refine ⟨(denominatorA tr i N).re / d, div_pos (denominatorA_pos _ _ _) hd,?_⟩
  intro X
  rw [thermalMean,h,tilted_heat he,Complex.ofReal_div,← denominatorA_real]
  ring

theorem packet_error (D : Notes tr) (i N : ℕ) (μ : Fin 4) (w w' : Word)
    (he : Even (tr.size i N)) (β' : ℝ) (hu : 0 ≤ u)
    (p : Size (packet D i N μ w w') B)
    (q : Size (1 : Config (tr.size i N) → Obs (tr.size i N)) C) :
    ‖originalRead (tr.β i N) (packet D i N μ w w') - denominatorA tr i N *
        thermalMean β' u 0 (packet D i N μ w w')‖ ≤
      estimate (tr.β i N) β' u 0 B C (packet D i N μ w w') :=
  separate he (packet_good _ _ _ _ _ _) p q _ _ hu le_rfl zero_le_one

#print axioms ThermalWords.even_lattice
#print axioms ThermalWords.same_factor
#print axioms ThermalWords.packet_error

end ThermalWords
end
