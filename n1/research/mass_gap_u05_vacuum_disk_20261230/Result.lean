import SeaDisk.Tests
import BoundaryWords.Result

/-! Finite-volume Taylor laws, a uniform truncation obstruction and a conditional application to ordered reflection. -/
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




def OccupationBounds : Prop :=
  ∀ (tr : Trajectory) (i : ℕ),
    (∀ (N : ℕ) (m : ℝ), 0 < m → m ≤ 1 →
      softCount tr i N m = 2 * meanOrder (tr.size i N) (tr.β i N) m) ∧
    (∀ (N : ℕ) (s m : ℝ), 0 < s → s ≤ m → m ≤ 1 →
      softCount tr i N s ≤ softCount tr i N m) ∧
    (∀ l : ℕ, ∀ᶠ N in atTop, ∀ ρ : ℝ, 0 ≤ ρ → tr.a N*ρ ≤ 1 → tr.a N ≤ ρ^2 →
      ∀ d : ℕ, (d:ℝ) ≤ width (tr.size i N) (tr.a N*ρ) →
        lowOrders (tr.size i N) (tr.β i N) (tr.a N*ρ) d ≤ tr.a N^l)

theorem occupation_bounds : OccupationBounds := by
  intro tr i
  exact ⟨fun N _ => soft_mean tr i N,fun N _ _ => soft_increasing tr i N,low_decay tr i⟩

def SparseTransfer : Prop :=
  ∀ {tr : Trajectory} (D : Notes tr), Covariant D.R →
    (∀ μ V, D.θ μ V = LatticeDag.Symmetry.lrefl (μ-1) V) →
    Conventions D → SparseReduction D → ReflectionPositiveO (exactNotes D)

theorem sparse_transfer : SparseTransfer := by
  intro tr D p q v h
  have t : BoundaryWords.ChiralTransfer := BoundaryWords.verified.2.2.2
  exact (t tr D p q v).2 ((same_reduction D).mp h)

def Claim : Prop := Equivalence ∧ PhysicalOrders ∧ OccupationBounds ∧ SparseTransfer

theorem verified : SeaDisk.Claim :=
  ⟨equivalence,physical_orders,occupation_bounds,sparse_transfer⟩

#print axioms SeaDisk.OccupationBounds
#print axioms SeaDisk.occupation_bounds
#print axioms SeaDisk.SparseTransfer
#print axioms SeaDisk.sparse_transfer
#print axioms SeaDisk.Claim
#print axioms SeaDisk.verified

end SeaDisk
end
