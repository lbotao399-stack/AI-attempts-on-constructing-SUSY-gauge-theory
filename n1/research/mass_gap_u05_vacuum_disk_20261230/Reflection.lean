import SeaDisk.Sparse
import BoundaryWords.Reduction

/-! Replace the unproved reference estimate by a sparse set of one-sided massless tests. The signed interface and the tests remain assumptions. -/
noncomputable section
namespace SeaDisk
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
open BoundaryWords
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




def SparseReduction (D : Notes tr) : Prop :=
  ∀ᶠ i in atTop, Dyadic tr i ∧
    ∀ (μ : Fin 4) (δ : ℝ), 0 < δ → ∀ (k : ℕ) (W : Fin k → Word),
      (∀ j, Strict tr i μ δ D.G (W j)) → Deficit (exactNotes D) i μ W

theorem dyadic_iff (tr : Trajectory) (i : ℕ) :
    Dyadic tr i ↔ BareTest tr i :=
  (sparse tr i).1.trans (exclusion_iff tr i)

theorem same_reduction (D : Notes tr) :
    SparseReduction D ↔ BoundaryReduction D := by
  simp only [SparseReduction,BoundaryReduction,dyadic_iff]

theorem reflection_of_sparse (p : Covariant D.R)
    (q : ∀ μ V, D.θ μ V = LatticeDag.Symmetry.lrefl (μ-1) V)
    (v : Conventions D) (h : SparseReduction D) : ReflectionPositiveO (exactNotes D) :=
  reflection_of_chiral p q v ((same_reduction D).mp h)

#print axioms SeaDisk.SparseReduction
#print axioms SeaDisk.dyadic_iff
#print axioms SeaDisk.same_reduction
#print axioms SeaDisk.reflection_of_sparse

end SeaDisk
end
