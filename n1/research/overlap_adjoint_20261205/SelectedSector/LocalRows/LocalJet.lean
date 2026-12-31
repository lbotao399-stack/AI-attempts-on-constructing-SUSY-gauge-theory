import LocalRows.LocalInput

/-! Bound the ordered samples and predictor responses using precisely the direction rates on their finite support. The stored sample itself is charged once. -/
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

variable (len : a.Length F C) (large : 2 ≤ A)
    (localRate : ∀ e ∈ a.links, Jet N x t D A (fun y => fundamental (V y e)))

include ht lt hd len large localRate in
theorem local_noise {v : E → SU2} (p : Jet N x t D A (fun y => fundamental (v y))) (c : Fin 3) :
    Jet N x t D (projectCost N (faceCost N A) (readCost a.b N (max F C) A w))
      (fun y => noise (m := max F C) g w forward a (V y) (v y) c) := by
  have l := noise_jet (V := restrict a.links ∘ V) ht lt hd (restrict_jet ht hd large localRate)
    g w forward len p c
  convert l using 1
  funext y
  have e := input_eq (a := a) (gauge_eq (a := a) g (restricted a.links (V y)))
  simp only [Function.comp_apply,noise,field,e]

include ht lt hd len large localRate in
theorem local_reading (c : Fin 3) (z : Coordinate n) :
    Jet N x t D (projectCost N (readCost a.b N (max F C) A w) (readCost a.b N (max F C) A w))
      (fun y => reading (m := max F C) g w forward a (V y) c z) := by
  have l := reading_jet (V := restrict a.links ∘ V) ht lt hd (restrict_jet ht hd large localRate)
    g w forward len c z
  convert l using 1
  funext y
  have e := input_eq (a := a) (gauge_eq (a := a) g (restricted a.links (V y)))
  have d := turned_eq (a := a) g (restricted a.links (V y)) z
  simp only [Function.comp_apply,reading,impulseAt,field,e,d]

end
end XuGap.LocalRows
#print axioms XuGap.LocalRows.local_noise
#print axioms XuGap.LocalRows.local_reading
