import BoundaryWords.Packets
import ThermalWords.DirectionTest

/-! Transfer from the boundary path. The physical vacuum controls the resolution threshold and the scalar multiplying the approximant. -/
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
variable {r : ℝ}

def changes (D : Notes tr) (i N : ℕ) (μ : Fin 4) (W : Fin k → Word) (u : ℝ) (d : ℕ) :
    Matrix (Fin k) (Fin k) ℂ :=
  fun x y => response (μ-1) (tr.β i N) u d (packets D i N μ W x y)

theorem same_start (hn : EvenBox (tr.size i N)) (D : Notes tr) (μ : Fin 4)
    (W : Fin k → Word) (u : ℝ) (d : ℕ) (x y : Fin k) :
    faceGrid D i N μ W u d x y - changes D i N μ W u d x y =
      meanGrid D i N μ W (tr.β i N) u x y - responseGrid D i N μ W (tr.β i N) u d x y := by
  have g := packet_good D i N μ (W x) (W y)
  simp only [faceGrid,meanMatrix,changes,packets,between_faces hn g,meanGrid,responseGrid,
    local_integral hn g,sub_sub_cancel]

theorem face_error (hn : EvenBox (tr.size i N)) (h : covers D i N μ W r u d)
    (hr : 0 < r) (x y : Fin k) :
    ‖shiftMatrix D i N μ W x y - vacuumRatio tr i N (tr.β i N) u d *
      (faceGrid D i N μ W u d x y - changes D i N μ W u d x y)‖ ≤ r := by
  rw [same_start hn]
  exact grid_error hn h hr _ x y

theorem face_form (hn : EvenBox (tr.size i N)) (h : covers D i N μ W r u d)
    (hr : 0 < r) (h1 : r ≤ 1) (hg : Gram (faceGrid D i N μ W u d)) (c : Fin k → ℂ)
    (v : upperTest (changes D i N μ W u d) c r) :
    CloseForm (shiftMatrix D i N μ W) c ((price c+2)*r) := by
  obtain ⟨a,ha,he⟩ := vacuumRatio_real hn (tr.β i N) u d
  have j := vacuumRatio_near hn (tr.β i N) hr h.1
  rw [he,← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at j
  have t : a ≤ 2 := by linarith [le_abs_self (a-1)]
  refine close_above hg ha.le t ?_ c v
  intro x y
  rw [← he]
  exact face_error hn h hr x y

#print axioms BoundaryWords.changes
#print axioms BoundaryWords.same_start
#print axioms BoundaryWords.face_error
#print axioms BoundaryWords.face_form

end BoundaryWords
end
