import LocalRows.Output

/-! The physical noise term is the oriented sample times the adjoint predictor. Its linear row uses the right logarithmic derivative, retaining the order of both matrices. -/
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

def project (f u : Mat2) (c : Fin 3) := coord c (f * adj u)

def projectCost (N : ℕ) (A B : ℝ) :=
  lift N (lift N (max A (lift N B (adj.contDiff (n := ∞)))) smooth_mul) smooth_colors

include ht lt hd in
theorem Jet.project {f u : E → Mat2} (p : Jet N x t D A f) (q : Jet N x t D B u)
    (c : Fin 3) :
    Jet N x t D (projectCost N A B) (fun y => LocalRows.project (f y) (u y) c) :=
  (p.mul ht lt hd (q.post ht lt hd adj.contDiff)).color ht lt hd c

def noise (a : Predictor n S T J K I) (U : Config n) (v : SU2) (c : Fin 3) :=
  project (face forward (fundamental v)) (field (m := m) g w forward a U) c

def reading (a : Predictor n S T J K I) (U : Config n) (c : Fin 3) (z : Coordinate n) :=
  project (impulseAt (m := m) g w forward a U z) (field (m := m) g w forward a U) c

variable (len : a.Length F C)

include ht lt hd h len in
theorem noise_jet {v : E → SU2} (p : Jet N x t D A (fun y => fundamental (v y))) (c : Fin 3) :
    Jet N x t D (projectCost N (faceCost N A) (readCost a.b N (max F C) A w))
      (fun y => noise (m := max F C) g w forward a (V y) (v y) c) :=
  (p.face ht lt hd forward).project ht lt hd (field_jet ht lt hd h g w forward len) c

include ht lt hd h len in
theorem reading_jet (c : Fin 3) (z : Coordinate n) :
    Jet N x t D (projectCost N (readCost a.b N (max F C) A w) (readCost a.b N (max F C) A w))
      (fun y => reading (m := max F C) g w forward a (V y) c z) :=
  (impulse_jet ht lt hd h g w forward len z).project ht lt hd
    (field_jet ht lt hd h g w forward len) c

end
end XuGap.LocalRows
#print axioms XuGap.LocalRows.project
#print axioms XuGap.LocalRows.projectCost
#print axioms XuGap.LocalRows.Jet.project
#print axioms XuGap.LocalRows.noise
#print axioms XuGap.LocalRows.reading
#print axioms XuGap.LocalRows.noise_jet
#print axioms XuGap.LocalRows.reading_jet
