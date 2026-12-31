import BoundaryWords.Reduction
import ThermalWords.Result

/-! Finite strip control, necessary and sufficient vacuum criteria, and conditional transfer to ordered massless reflection positivity. -/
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


def ChiralTransfer : Prop :=
  ∀ (tr : Trajectory) (D : Notes tr), Covariant D.R →
    (∀ μ V, D.θ μ V = LatticeDag.Symmetry.lrefl (μ-1) V) → Conventions D →
    (∀ i, BareTest tr i → ∀ (μ : Fin 4) (δ : ℝ), 0 < δ → ∀ (k : ℕ) (W : Fin k → Word),
      (∀ j, Strict tr i μ δ D.G (W j)) → ∀ l : ℕ, ∀ᶠ N in atTop, ∀ x y,
        ‖actualMatrix (exactNotes D) i N μ W x y - shiftMatrix (exactNotes D) i N μ W x y‖ ≤
          tr.a N ^ l) ∧
    (BoundaryReduction D → ReflectionPositiveO (exactNotes D))

theorem chiral_transfer : ChiralTransfer := by
  intro tr D p q v
  exact ⟨fun _ t _ _ h _ _ w => chiral_step p q v t h w,reflection_of_chiral p q v⟩

def Claim : Prop := StripControl ∧ FaceControl ∧ VacuumTests ∧ ChiralTransfer

theorem verified : BoundaryWords.Claim :=
  ⟨strip_control,face_control,vacuum_tests,chiral_transfer⟩

#print axioms BoundaryWords.ChiralTransfer
#print axioms BoundaryWords.chiral_transfer
#print axioms BoundaryWords.Claim
#print axioms BoundaryWords.verified

end BoundaryWords
end
