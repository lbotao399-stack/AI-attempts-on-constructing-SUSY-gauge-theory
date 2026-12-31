import LocalRows.Disk
import LocalRows.Gauge

/-! Differentiate the smooth normalized mean in its input, then evaluate that continuous linear derivative on the original marked variation. -/
namespace XuGap.LocalRows
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1GaugeAdmissionU01
open HeldChart (speed)
open Filter Topology
open scoped Matrix.Norms.Operator ContDiff
variable {E Y Z : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {N : ℕ} {x : E} {t D A B : ℝ} {f : E → Y} {g : E → Z}

open PatchGap (Input Bond squared normalize)
variable {S T I : Type} [Fintype S] [Fintype T] [Fintype I] (b : Bond S T I)
    (m : ℕ) (w : ℝ)

def response (q : Input S T I × Input S T I) :=
  (safe b m w q.1, fderiv ℝ (safe b m w) q.1 q.2)

theorem smooth_tangent {u : Y → Z} (p : ContDiff ℝ ∞ u) :
    ContDiff ℝ ∞ (fun q : Y × Y => (u q.1,fderiv ℝ u q.1 q.2)) := by
  have d := p.fderiv_right (m := ∞) (by simp)
  exact (p.comp contDiff_fst).prodMk ((d.comp contDiff_fst).clm_apply contDiff_snd)

theorem smooth_response : ContDiff ℝ ∞ (response b m w) :=
  smooth_tangent (smooth_safe b m w)

variable [FiniteDimensional ℝ Y] {k : Y × Y → Z}

def pairedCost (N : ℕ) (A B : ℝ) (s : ContDiff ℝ ∞ k) := lift N (max A B) s

theorem paired {g : E → Y} (ht : 0 ≤ t) (lt : t ≤ 1) (hd : 0 ≤ D)
    (p : Jet N x t D A f) (q : Jet N x t D B g) (s : ContDiff ℝ ∞ k) :
    Jet N x t D (pairedCost N A B s) (fun y => k (f y,g y)) :=
  (p.pair ht hd q).post ht lt hd s

def responseCost (N : ℕ) (A : ℝ) :=
  pairedCost N (dataCost N (rotateCost N A) m) (3*dataCost N (rotateCost N A) m)
    (smooth_response b m w)

variable {n F C : ℕ} [NeZero n] {J K : Type} [Fintype J] [Fintype K]
    {V : E → Config n} {a : PatchGap.Predictor n S T J K I}
    (g : Site n → SU2) (ht : 0 ≤ t) (lt : t ≤ 1) (hd : 0 ≤ D)
    (h : ∀ e, Jet N x t D A (fun y => fundamental (V y e)))

include ht lt hd h in
theorem response_jet (len : a.Length F C) (z : PhysicalWindows.Coordinate n) :
    Jet N x t D (responseCost a.b (max F C) w N A)
      (fun y => response a.b (max F C) w
        (a.input (PatchGap.gauge g (V y)),a.turned (V y) z g)) :=
  paired ht lt hd (input ht lt hd (gauge_jet ht lt hd h g) len)
    (turned ht lt hd h g len z) (smooth_response _ _ _)

end
end XuGap.LocalRows
#print axioms XuGap.LocalRows.response
#print axioms XuGap.LocalRows.smooth_tangent
#print axioms XuGap.LocalRows.smooth_response
#print axioms XuGap.LocalRows.pairedCost
#print axioms XuGap.LocalRows.paired
#print axioms XuGap.LocalRows.responseCost
#print axioms XuGap.LocalRows.response_jet
