import ThermalWords.LocalTolerance
import ThermalWords.MeanGram

/-! The nearby denominator divided by the original one is a positive scalar. The resolution fixes it to relative error at most r. -/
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
open scoped ComplexOrder
variable {d : ℕ} {r : ℝ}

def vacuumRatio (tr : Trajectory) (i N : ℕ) (β' u : ℝ) (d : ℕ) :=
  nearRead (tr.β i N) β' u d (1 : Config (tr.size i N) → Obs (tr.size i N)) / denominatorA tr i N

theorem vacuumRatio_real (hn : EvenBox (tr.size i N)) (β' u : ℝ) (d : ℕ) :
    ∃ a : ℝ, 0 < a ∧ vacuumRatio tr i N β' u d = (a:ℂ) := by
  obtain ⟨t,ht,h⟩ := adjusted_positive hn (tr.β i N) β' u d 0
  rw [moment_start] at h
  refine ⟨t / (denominatorA tr i N).re,div_pos ht (denominatorA_pos _ _ _),?_⟩
  rw [vacuumRatio,nearRead,← show nearVac (tr.size i N) (tr.β i N) β' u d =
    nearby (tr.β i N) β' u d (1 : Config (tr.size i N) → Obs (tr.size i N)) from rfl,h,
    Complex.ofReal_div,← denominatorA_real]

theorem vacuumRatio_near (hn : EvenBox (tr.size i N)) (β' : ℝ) (hr : 0 < r)
    (h : resolves (tr.β i N) (r*‖denominatorA tr i N‖) u d
      (1 : Config (tr.size i N) → Obs (tr.size i N))) : ‖vacuumRatio tr i N β' u d - 1‖ ≤ r := by
  have e := (near_resolution hn (good_one _) β'
    (mul_pos hr (norm_pos_iff.mpr (denominatorA_nz tr i N))) h).2
  rw [vacuumRatio,div_sub_one (denominatorA_nz tr i N),norm_div,
    div_le_iff₀ (norm_pos_iff.mpr (denominatorA_nz tr i N))]
  exact e

#print axioms ThermalWords.vacuumRatio
#print axioms ThermalWords.vacuumRatio_real
#print axioms ThermalWords.vacuumRatio_near

end ThermalWords
end
