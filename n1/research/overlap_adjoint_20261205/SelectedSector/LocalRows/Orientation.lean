import LocalRows.Response

/-! Undo the two endpoint gauges before reversing the output, taking the adjoint of the tangent as well as the matrix. -/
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

def face (M : Mat2) := if forward then M else adj M

theorem smooth_face : ContDiff ℝ ∞ (face forward) := by
  cases forward
  · exact adj.contDiff
  exact contDiff_id

theorem face_fund (u : SU2) : face forward (fundamental u) = fundamental (orient forward u) := by
  cases forward <;> rfl

def faceCost (N : ℕ) (A : ℝ) :=
  max (lift N A (smooth_face true)) (lift N A (smooth_face false))

include ht lt hd in
theorem Jet.face {f : E → Mat2} (p : Jet N x t D A f) :
    Jet N x t D (faceCost N A) (fun y => LocalRows.face forward (f y)) := by
  refine (p.post ht lt hd (smooth_face forward)).enlarge ht hd ?_
  cases forward
  · exact le_max_right _ _
  exact le_max_left _ _

def readCost (b : PatchGap.Bond S T I) (N m : ℕ) (A w : ℝ) :=
  faceCost N (rotateCost N (responseCost b m w N A))

def field (a : Predictor n S T J K I) (U : Config n) :=
  face forward (wrap (g a.start)⁻¹ (g a.finish)⁻¹ (safe a.b m w (a.input (gauge g U))))

def impulseAt (a : Predictor n S T J K I) (U : Config n) (z : Coordinate n) :=
  face forward (wrap (g a.start)⁻¹ (g a.finish)⁻¹
    (fderiv ℝ (safe a.b m w) (a.input (gauge g U)) (a.turned U z g)))

end
end XuGap.LocalRows
#print axioms XuGap.LocalRows.face
#print axioms XuGap.LocalRows.smooth_face
#print axioms XuGap.LocalRows.face_fund
#print axioms XuGap.LocalRows.faceCost
#print axioms XuGap.LocalRows.Jet.face
#print axioms XuGap.LocalRows.readCost
#print axioms XuGap.LocalRows.field
#print axioms XuGap.LocalRows.impulseAt
