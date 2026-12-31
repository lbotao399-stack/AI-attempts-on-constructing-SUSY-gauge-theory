import BoundaryWords.ExactGrowth
import BoundaryWords.SignedCells

/-! For exact ordered centering the two remaining estimates are a partition ratio and a directional lower bound on interface correlations. -/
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

def MeanTest (D : Notes tr) : Prop :=
  ∀ᶠ i in atTop, (∃ M,Reference tr i M) ∧
    ∀ (μ : Fin 4) (δ : ℝ), 0 < δ → ∀ (k : ℕ) (W : Fin k → Word),
      (∀ j, Strict tr i μ δ D.G (W j)) → Deficit (exactNotes D) i μ W

theorem mean_cells (h : MeanTest D) : CellTest (exactNotes D) (exactNumbers D.R) := by
  filter_upwards [h] with i e
  obtain ⟨M,q⟩ := e.1
  exact ⟨exact_powers q D.R,e.1,e.2⟩

theorem reflection_of_exact (p : Covariant D.R)
    (q : ∀ μ V, D.θ μ V = LatticeDag.Symmetry.lrefl (μ-1) V)
    (v : Conventions D) (h : MeanTest D) : ReflectionPositiveO (exactNotes D) :=
  reflection_of_cells (exact_data p q) (exact_conventions v) (mean_cells h)

theorem exact_half_step (p : Covariant D.R)
    (q : ∀ μ V, D.θ μ V = LatticeDag.Symmetry.lrefl (μ-1) V)
    (v : Conventions D) (m : Reference tr i M)
    (hd : 0 < δ) (hw : ∀ j, Strict tr i μ δ D.G (W j)) (l : ℕ) :
    ∀ᶠ N in atTop, ∀ x y,
      ‖actualMatrix (exactNotes D) i N μ W x y - shiftMatrix (exactNotes D) i N μ W x y‖ ≤
        tr.a N ^ l :=
  fast_matrix (exact_conventions v) (exact_data p q) m (exact_powers m D.R) hd hw l

#print axioms BoundaryWords.MeanTest
#print axioms BoundaryWords.mean_cells
#print axioms BoundaryWords.reflection_of_exact
#print axioms BoundaryWords.exact_half_step

end BoundaryWords
end
