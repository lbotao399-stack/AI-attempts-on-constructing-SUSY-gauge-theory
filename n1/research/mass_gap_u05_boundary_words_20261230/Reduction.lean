import BoundaryWords.LocalTests
import BoundaryWords.Interface

/-! For the exact ordered mean the two remaining size conditions are a chiral one-point bound and a signed surface estimate. -/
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


def BoundaryReduction (D : Notes tr) : Prop :=
  ∀ᶠ i in atTop, BareTest tr i ∧
    ∀ (μ : Fin 4) (δ : ℝ), 0 < δ → ∀ (k : ℕ) (W : Fin k → Word),
      (∀ j, Strict tr i μ δ D.G (W j)) → Deficit (exactNotes D) i μ W

theorem reduction_iff (D : Notes tr) : BoundaryReduction D ↔ MeanTest D := by
  simp only [BoundaryReduction,MeanTest,bare_iff]

theorem reflection_of_chiral (p : Covariant D.R)
    (q : ∀ μ V, D.θ μ V = LatticeDag.Symmetry.lrefl (μ-1) V)
    (v : Conventions D) (h : BoundaryReduction D) : ReflectionPositiveO (exactNotes D) :=
  reflection_of_exact p q v ((reduction_iff D).mp h)

theorem chiral_step (p : Covariant D.R)
    (q : ∀ μ V, D.θ μ V = LatticeDag.Symmetry.lrefl (μ-1) V)
    (v : Conventions D) (t : BareTest tr i)
    (hd : 0 < δ) (hw : ∀ j, Strict tr i μ δ D.G (W j)) (l : ℕ) :
    ∀ᶠ N in atTop, ∀ x y,
      ‖actualMatrix (exactNotes D) i N μ W x y - shiftMatrix (exactNotes D) i N μ W x y‖ ≤
        tr.a N ^ l := by
  obtain ⟨_,e⟩ := (bare_iff _ _).mp t
  exact exact_half_step p q v e hd hw l

#print axioms BoundaryWords.BoundaryReduction
#print axioms BoundaryWords.reduction_iff
#print axioms BoundaryWords.reflection_of_chiral
#print axioms BoundaryWords.chiral_step

end BoundaryWords
end
