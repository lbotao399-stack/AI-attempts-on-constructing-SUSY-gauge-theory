import LocalRows.Orientation

/-! Apply the real derivative of the normalized template to the rotated sum over marked visits. The output and response share one constant for either orientation. -/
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

variable (ht : 0 ≤ t) (lt : t ≤ 1) (hd : 0 ≤ D)

open PatchGap (value tangent word linear impulse adj)
open PhysicalWindows (Coordinate)
variable {n : ℕ} {V : E → Config n}
    {p : List (Link n × Bool)} {q : Link n × Bool} {z : Coordinate n}

open PatchGap (Fan Predictor Input Pairs)
variable [NeZero n] {S T J K I : Type} [Fintype S] [Fintype T]
    [Fintype J] [Fintype K] [Fintype I] {m F C : ℕ}
    {u : Fan n S J} {a : Predictor n S T J K I}
variable (h : ∀ e, Jet N x t D A (fun y => fundamental (V y e)))

open PatchGap (wrap gauge coord)
open AxialCopies (predict orient)
variable (g : Site n → SU2) (w : ℝ) (forward : Bool)

variable (len : a.Length F C)

include ht lt hd h len in
theorem field_jet :
    Jet N x t D (readCost a.b N (max F C) A w)
      (fun y => field (m := max F C) g w forward a (V y)) := by
  let z : Coordinate n := ((a.start,0),0)
  exact ((response_jet w g ht lt hd h len z).fst.wrap ht lt hd
    (g a.start)⁻¹ (g a.finish)⁻¹).face ht lt hd forward

include ht lt hd h len in
theorem impulse_jet (z : Coordinate n) :
    Jet N x t D (readCost a.b N (max F C) A w)
      (fun y => impulseAt (m := max F C) g w forward a (V y) z) :=
  ((response_jet w g ht lt hd h len z).snd.wrap ht lt hd
    (g a.start)⁻¹ (g a.finish)⁻¹).face ht lt hd forward

def colors (M : Mat2) (c : Fin 3) := coord c M

theorem smooth_colors : ContDiff ℝ ∞ colors :=
  contDiff_pi.mpr fun i => (coord i).contDiff

include ht lt hd in
theorem Jet.color {f : E → Mat2} (p : Jet N x t D A f) (c : Fin 3) :
    Jet N x t D (lift N A smooth_colors) (fun y => coord c (f y)) :=
  (p.post ht lt hd smooth_colors).contract (ContinuousLinearMap.proj c)
    (fun y => norm_le_pi_norm y c)

end
end XuGap.LocalRows
#print axioms XuGap.LocalRows.field_jet
#print axioms XuGap.LocalRows.impulse_jet
#print axioms XuGap.LocalRows.colors
#print axioms XuGap.LocalRows.smooth_colors
#print axioms XuGap.LocalRows.Jet.color
