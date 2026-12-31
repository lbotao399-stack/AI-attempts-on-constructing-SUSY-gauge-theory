import BoundaryWords.RealPath
import BoundaryWords.FaceError

/-! The signed integrated surface response in every physical direction is real. No separate bound for its imaginary part is needed. -/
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

def along (D : Notes tr) (i N : ℕ) (μ : Fin 4) (W : Fin k → Word) (u : ℝ) (d : ℕ) (s : ℝ) :=
  pathMean (μ-1) (tr.β i N) u d s (packets D i N μ W)

theorem along_real (p : NumberData D z) (hd : 0 < δ)
    (hw : ∀ j, Strict tr i μ δ D.G (W j)) :
    ∀ᶠ N in atTop, ∀ u, 0 ≤ u → ∀ d s c, (quadratic c (along D i N μ W u d s)).im = 0 := by
  filter_upwards [boxes tr i,packet_witness p hd hw,
    eventually_all.mpr (fun j => physical_fine D hd (hw j))] with N hn e h u hu d s c
  exact path_mean_real hn h (e u) (tr.β_nonneg i N) hu d s c

theorem difference_grid (hn : EvenBox (tr.size i N)) (D : Notes tr) (μ : Fin 4)
    (W : Fin k → Word) (u : ℝ) (d : ℕ) :
    (changes D i N μ W u d : Fin k → Fin k → ℂ) =
      fun x y => along D i N μ W u d 1 x y - along D i N μ W u d 0 x y := by
  funext x y
  have g := packet_good D i N μ (W x) (W y)
  simp only [changes,packets,between_faces hn g,surfaceMean,surfaceRead,along,pathMean,
    pathMatrix,nearVac,moment_start,nearRead]

theorem changes_real (p : NumberData D z) (hd : 0 < δ)
    (hw : ∀ j, Strict tr i μ δ D.G (W j)) :
    ∀ᶠ N in atTop, ∀ u, 0 ≤ u → ∀ d c, (quadratic c (changes D i N μ W u d)).im = 0 := by
  filter_upwards [boxes tr i,along_real p hd hw] with N hn h u hu d c
  rw [difference_grid hn,quadratic_difference,Complex.sub_im,h u hu,h u hu,sub_self]

#print axioms BoundaryWords.along
#print axioms BoundaryWords.along_real
#print axioms BoundaryWords.difference_grid
#print axioms BoundaryWords.changes_real

end BoundaryWords
end
