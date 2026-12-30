import ThermalWords.Connected

/-! Finite additivity of the signed covariance with a fixed link measure and interpolation. -/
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
variable {M K : Config n → ℝ} {ι : Type}
variable {M' : ι → Config n → ℝ}

theorem moment_sum (β : ℝ) (l : Continuous L) (h : Continuous f) (t : ℝ)
    (s : Finset ι) (p : ∀ i ∈ s, Continuous (M' i)) :
    moment β L (logInsertion (fun U => ∑ i ∈ s, M' i U) f) t =
      ∑ i ∈ s, moment β L (logInsertion (M' i) f) t := by
  simp only [moment,linkRead,logInsertion,Complex.ofReal_sum,Finset.mul_sum,Finset.sum_mul]
  apply integral_finset_sum
  intro i hi
  exact summable_links (β:=β) ((log_insert_continuous (p i hi) h).mul (tilt_continuous l t))

theorem marked_sum (β : ℝ) (l : Continuous L) (h : Continuous f) (q : Continuous g) (t : ℝ)
    (s : Finset ι) (p : ∀ i ∈ s, Continuous (M' i)) :
    marked β L f g (fun U => ∑ i ∈ s, M' i U) t =
      ∑ i ∈ s, marked β L f g (M' i) t := by
  simp only [marked,ratio,moment_sum β l h t s p,moment_sum β l q t s p,
    Finset.sum_div,Finset.mul_sum,Finset.sum_sub_distrib]

theorem connected_sum (l : Continuous L) (h : Continuous f) (q : Continuous g)
    (ne : ∀ t, moment β L g t ≠ 0) (s : Finset ι) (p : ∀ i ∈ s, Continuous (M' i)) :
    connected β L f g (fun U => ∑ i ∈ s, M' i U) = ∑ i ∈ s, connected β L f g (M' i) := by
  simp only [connected,marked_sum β l h q _ s p]
  exact intervalIntegral.integral_finset_sum fun i hi =>
    (marked_cont l h q ne (p i hi)).intervalIntegrable _ _

#print axioms ThermalWords.moment_sum
#print axioms ThermalWords.marked_sum
#print axioms ThermalWords.connected_sum

end ThermalWords
end
