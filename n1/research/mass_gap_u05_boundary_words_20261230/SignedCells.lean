import BoundaryWords.SmallDeficit

/-! The remaining sign condition can be given in terms of individual cells, or only after summation over both interfaces. -/
noncomputable section
namespace BoundaryWords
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
open ThermalWords
open XuGap.ActualU1AdjointAlgebraU01 XuGap.ActualU1WilsonFrameU01
open XuGap.ActualU1BlockShiftU01 XuGap.ActualU1GaugeAdmissionU01
open XuGap.ActualMicroscopicRowsU01 LatticeDag.Periodic
variable {a : Fin 4} {x y : Site n} {d k : ℕ} {U V : Config n}
variable {u β s t : ℝ}
open scoped Classical ComplexOrder
open LatticeDag.BoundsSplit LatticeDag.OneMap
variable {tr : Trajectory} {i N : ℕ} {μ : Fin 4} {δ : ℝ}
variable {D : Notes tr} {W : Fin k → Word} {z : Constants}
variable {r m η : ℝ}

variable {M : ℕ → ℝ} {K : Label → ℕ} {b l : ℕ}
variable {c : Fin k → ℂ} {ε : ℝ}

def CellTest (D : Notes tr) (z : Constants) : Prop :=
  ∀ᶠ i in atTop, ScalarPowers tr z i ∧ (∃ M, Reference tr i M) ∧
    ∀ (μ : Fin 4) (δ : ℝ), 0 < δ → ∀ (k : ℕ) (W : Fin k → Word),
      (∀ j, Strict tr i μ δ D.G (W j)) → Deficit D i μ W

theorem reflection_of_cells (p : NumberData D z) (v : Conventions D)
    (h : CellTest D z) : ReflectionPositiveO D := by
  apply reflection_of_log p v
  filter_upwards [h] with i hi
  exact ⟨hi.1,hi.2.1,fun μ δ hd k W hw => (hi.2.2 μ δ hd k W hw).upper⟩

#print axioms BoundaryWords.CellTest
#print axioms BoundaryWords.reflection_of_cells

end BoundaryWords
end
