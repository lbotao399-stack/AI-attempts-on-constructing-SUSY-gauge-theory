import SeaDisk.Perturbation
import BoundaryWords.SegmentIntegral

/-! A uniform bound on the full undivided, integrated observable. The matrix perturbation can depend on every link. -/
noncomputable section
namespace SeaDisk
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function MeasureTheory
open XuGap.OriginalMeasure XuGap.ActualFiniteSU2OverlapU01
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
open ThermalWords BoundaryWords
open XuGap.ActualU2GaugeMass XuGap.ActualU1SignScalarU01
open LatticeGap hiding Good
open LatticeDag.Compact LatticeDag.Exchange
variable {n : ℕ} [NeZero n] {U : Config n} {β m t r : ℝ}
variable {z : ℂ} {k d : ℕ} {A B : Op n}
open XuGap.ActualU2VacuumSign XuGap.ActualU2PfaffianBinomial
open XuGap.ActualU2PfaffianCongruence XuGap.ActualU2AdmittedSkew
open XuGap.ActualU1SourceWellDefinedU01
open TwistedVacuum PairedWords
variable {P : Config n → Obs n}
variable {S : Config n → Op n} {L : ℝ}

def Near (β : ℝ) (S : Config n → Op n) (r : ℝ) : Prop :=
  ∀ U, gaugeDensity β U ≠ 0 → ‖S U-overlap U‖ ≤ r

def partition (β : ℝ) (S : Config n → Op n) := linkRead β (inserted S 1)

def Probeable (β : ℝ) (S : Config n → Op n) := SummableLinks β (inserted S 1)

theorem perturb_cost (he : Even n) (q : P ∈ Good n) (p : 0 < m) (b : m ≤ 1)
    (v : Near β S r) (j : SummableLinks β (inserted S P)) :
    ‖linkRead β (inserted S P) - linkRead β (sharpValue P 0)‖ ≤
      seaCost β m P * loss (drift n m r) := by
  rw [linkRead,linkRead,seaCost,← integral_sub j
    (show SummableLinks β (sharpValue P 0) from LatticeDag.Compact.good_integrable β 0 q),
    ← integral_mul_const]
  apply norm_integral_le_of_norm_le ((seaCost_int q β m).mul_const _)
  apply Eventually.of_forall
  intro U
  dsimp only
  by_cases h : gaugeDensity β U = 0
  · simp [seaDensity,h]
  rw [← mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (gauge_density_nonnegative β U),seaDensity,mul_assoc,mul_assoc,
    ← mul_assoc ‖vacuum U m‖,on_original,inserted]
  exact mul_le_mul_of_nonneg_left (perturb_env he h p b (v U h) _)
    (gauge_density_nonnegative β U)

theorem partition_cost (he : Even n) (p : 0 < m) (b : m ≤ 1)
    (v : Near β S r) (j : Probeable β S) :
    ‖partition β S - denominator (n:=n) β 0‖ ≤
      ‖denominator (n:=n) β m‖ * loss (drift n m r) := by
  have e := perturb_cost he (good_one n) p b v j
  rwa [sharp_one,seaCost_one he p b] at e

#print axioms SeaDisk.Near
#print axioms SeaDisk.partition
#print axioms SeaDisk.Probeable
#print axioms SeaDisk.perturb_cost
#print axioms SeaDisk.partition_cost

end SeaDisk
end
