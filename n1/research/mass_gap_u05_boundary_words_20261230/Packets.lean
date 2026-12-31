import BoundaryWords.Positive
import PairedWords.PhysicalHeat

/-! The actual ordered doubled words supply the source identity for the reflected product, including odd words. -/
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

def packets (D : Notes tr) (i N : ℕ) (μ : Fin 4) (W : Fin k → Word)
    (x y : Fin k) : Config (tr.size i N) → Obs (tr.size i N) :=
  packet D i N μ (W x) (W y)

def faceGrid (D : Notes tr) (i N : ℕ) (μ : Fin 4) (W : Fin k → Word) (u : ℝ) (d : ℕ) :=
  meanMatrix (μ-1) (tr.β i N) u d (packets D i N μ W)

theorem packet_witness (p : NumberData D z) (hd : 0 < δ)
    (hw : ∀ j, Strict tr i μ δ D.G (W j)) :
    ∀ᶠ N in atTop, ∀ u, witnessed (μ-1) u false
      (fun j => fieldProduct D i N μ (W j)) (packets D i N μ W) := by
  have f := eventually_all.mpr fun x => eventually_all.mpr fun y =>
    same_comparison D hd (hw x) (hw y)
  filter_upwards [f,boxes tr i,p.valid hw] with N e hn h u x y U
  exact (e x y U u 0).trans (by rw [joined_link hn hd (hw x) (W y) (h x)]; rfl)

theorem face_positive (p : NumberData D z) (hd : 0 < δ)
    (hw : ∀ j, Strict tr i μ δ D.G (W j)) :
    ∀ᶠ N in atTop, ∀ u, 0 ≤ u → ∀ d, (faceGrid D i N μ W u d).PosSemidef := by
  filter_upwards [boxes tr i,packet_witness p hd hw,
    eventually_all.mpr (fun j => physical_fine D hd (hw j))] with N hn e h u hu d
  exact mean_positive hn h (e u) (tr.β_nonneg i N) hu d

#print axioms BoundaryWords.packets
#print axioms BoundaryWords.faceGrid
#print axioms BoundaryWords.packet_witness
#print axioms BoundaryWords.face_positive

end BoundaryWords
end
