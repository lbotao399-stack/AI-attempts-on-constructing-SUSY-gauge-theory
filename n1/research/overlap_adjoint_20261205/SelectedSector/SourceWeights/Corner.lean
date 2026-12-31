import SourceWeights.Multiply

/-! The first letter of the oriented traversal supplies the true transport base. The opposite corner moves both distinct directions in one unit of maximum distance. -/
namespace XuGap.SourceWeights
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1GaugeAdmissionU01
open ActualNativeSignedRootedPredictor851 ActualNativeLocalGapRow851
open ActualNativeFaceSelectorBall851 hiding Site
open ActualStoredFaceSelectorPrice851 (anchor)
open LocalRows (tau Jet)
open PatchGap (rot adj coord)
open TreeSlice (travel)
open FrozenLog (angular)
open Filter Topology
open scoped Matrix.Norms.Operator ContDiff
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N P : ℕ} {x : E} {t D A B W α ρ : ℝ} {f g : E → ℝ}
    {m n l : ℕ} [NeZero m] [NeZero n] [NeZero l] {u v : E → SU2}
    {U : E → Config n} {z : Site n} {p : List Step}

variable (ht : 0 ≤ t) (lt : t ≤ 1) (hd : 0 ≤ D)

open AxialCopies (center cell copied)
open HeldChart (left)
open LocalRows (tau_nn tau_move)
variable {L : Link m → E →L[ℝ] (Fin 3 → ℝ)} {V : Config m}
    {o : ActualNativeFaceSelectorBall851.Site m} (hw : 0 ≤ W) (le : ∀ e, ‖L e‖ ≤ W*tau P o e.1)

variable {loc : Site n → Site m} (proj : Projects loc) (vel : Carries N x t D P o loc U)
    {y : Site m} {r : ℕ}

open WindowJets (marked)
open WickJets (priced)
variable {cut : ℕ} {b : Site m} (hρ : 0 < ρ)

open AxialCopies (Geometry Terms Admitted Bonds Squares entries)
open PhysicalWindows (Coordinate liveLinks parents keep held)
open PatchGap (Bond Data Plaquette potential rows oriented)
variable {H S T J K I : Type}
    [Fintype S] [Fintype T] [Fintype J] [Fintype K] [Fintype I]
    {a : Geometry H l m S T J K I} {d : Terms H l m}
    {tree live : Finset (Link (l*m))} {seeds : Finset (ActualNativeFaceSelectorBall851.Site m)}
    {F C R B₀ M : ℕ} {s : Finset (Bond S T I)} {k δ r₀ w : ℝ} {h i : H}
    {e : Link m} {q q' : Plaquette (l*m)} {c : Fin 3} {j : Fin 2}
    {X : E → Data H (l*m) m} {Z : ℝ}

open PatchGap (loop possible)
variable {p₀ : Plaquette n} {path : List (Link n × Bool)}

theorem diagonal (x : Site n) (i j : Fin 4) (h : i ≠ j) :
    nativeSupDist (anchor x) (anchor (advance (advance x i) j)) ≤ 1 := by
  refine OccupiedCover.distance_le
    (r := fun k => (if k = i then 1 else 0) + (if k = j then 1 else 0)) ?_ ?_
  · funext k
    simp only [torusShift,SignedRows.forward_site,Int.cast_add,apply_ite Int.cast,
      Int.cast_one,Int.cast_zero,add_assoc]
  intro k
  by_cases hi : k = i
  · simp [hi,h]
  by_cases hj : k = j <;> simp [hi,hj,Ne.symm h]

theorem incident {e : Link n} (h : e ∈ possible (loop (oriented p₀))) :
    nativeSupDist (anchor p₀.1) (anchor (advance e.1 e.2)) ≤ 1 := by
  simp only [possible,loop,oriented,List.map_cons,List.map_nil,List.mem_toFinset,
    List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl
  · exact PatchGap.one_step _ _
  · exact diagonal _ _ _ (ne_of_lt p₀.2.property)
  · exact diagonal _ _ _ (ne_of_gt p₀.2.property)
  exact PatchGap.one_step _ _

def corner (p : Plaquette n) (path : List (Link n × Bool)) : Site n :=
  match path with
  | [] => p.1
  | (e,forward)::_ => if forward then e.1 else advance e.1 e.2

theorem at_corner (h : AxialCopies.traversal (oriented p₀) path) :
    nativeSupDist (anchor p₀.1) (anchor (corner p₀ path)) ≤ 1 := by
  cases path with
  | nil => have := h.length; simp at this
  | cons e p =>
    have m : e.1 ∈ possible (loop (oriented p₀)) := by
      rw [← h.set]
      simp [possible]
    simp only [corner]
    split
    · exact PatchGap.one_away _ m
    exact incident m

end
end XuGap.SourceWeights
#print axioms XuGap.SourceWeights.diagonal
#print axioms XuGap.SourceWeights.incident
#print axioms XuGap.SourceWeights.corner
#print axioms XuGap.SourceWeights.at_corner
