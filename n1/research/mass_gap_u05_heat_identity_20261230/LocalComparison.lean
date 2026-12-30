import ThermalWords.AdjustedPath
import ThermalWords.Relative

/-! Integrating the local insertion compares the normalized means. Both errors at the original endpoint use the same absolute tolerance. -/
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
open XuGap.ActualU1SourceWellDefinedU01
variable {d k : ℕ} {x y : Site n} {V : Config n}
variable {δ : ℝ}

def nearRead (β β' u : ℝ) (d : ℕ) (P : Config n → Obs n) :=
  linkRead β (nearby β β' u d P)

def localInsertion (β β' u : ℝ) (d : ℕ) (P : Config n → Obs n) :=
  ∫ s in (0:ℝ)..1,
    covariance β (actionCut β β' u d) (nearby β β' u d P) (nearVac n β β' u d) s

theorem local_integral (hn : EvenBox n) (g : P ∈ Good n) (β β' u : ℝ) (d : ℕ) :
    localInsertion β β' u d P =
      thermalMean β' u 0 P - nearRead β β' u d P / nearRead β β' u d (1 : Config n → Obs n) := by
  have h := integrated_covariance (cut_cont _ _ _ _ _) (near_cont g β β' u d)
    (nearVac_cont _ _ _ _ _) (adjusted_ne hn β β' u d)
  simpa only [ratio,nearVac,adjusted_end,moment_start,nearRead,thermalMean] using h

theorem near_ne (hn : EvenBox n) (β β' u : ℝ) (d : ℕ) :
    nearRead β β' u d (1 : Config n → Obs n) ≠ 0 := by
  have h := adjusted_ne hn β β' u d 0
  rwa [moment_start] at h

theorem near_resolution (hn : EvenBox n) (g : P ∈ Good n) (β' : ℝ) (ht : 0 < t)
    (h : resolves β t u d P) :
    ‖nearRead β β' u d P - linkRead β (sharpValue P 0)‖ ≤ t ∧
    ‖nearRead β β' u d (1 : Config n → Obs n) - denominator (n:=n) β 0‖ ≤ t := by
  obtain ⟨p,q,r⟩ := resolved ht h.2.2.2
  have v := (near_bound hn (good_one n) p h.2.1 q β β').trans (resolved ht h.2.2.1).2.2
  rw [sharp_one] at v
  exact ⟨(near_bound hn g p h.2.1 q β β').trans r,v⟩

#print axioms ThermalWords.nearRead
#print axioms ThermalWords.localInsertion
#print axioms ThermalWords.local_integral
#print axioms ThermalWords.near_ne
#print axioms ThermalWords.near_resolution

end ThermalWords
end
