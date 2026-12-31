import SourceWeights.Energy

/-! The cross-scale factor joins the real fine anchor to each coarse root, with one cutoff per factor. Flag clearance is needed only at the reached target and its numerical neighborhoods. -/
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

open ActualNativeCurvatureChord851 (chord)
open PatchGap (word projectionCost projection_nn)
variable {p₀ p₁ : Plaquette m} {path : List (Link m × Bool)}
    (orient : AxialCopies.traversal (oriented p₀) path)
    (nn : 0 ≤ δ) (small : δ ≤ k*t) (clear : anchor p₀.1 ∉ AxialCopies.bad V δ)

variable {σ β : ℝ} {O : Output m}
    (hδ : 0 < δ) (hσ : 0 < σ) (out : Proper O l ρ Z)

variable {start : Site (l*m)} {pull : Source m → List (Lift (l*m))}
    (odd : l = 2*(l/2)+1)
    (row : Row id start (fun p => AxialCopies.root l (O.base p.1)) pull ρ Z)

def required (l cut : ℕ) (δ σ : ℝ) :=
  (cut:ℝ) + max ((↑(cut/l):ℝ)+1) (inspect δ σ + 3)

variable (safe : Safe V δ (cell l m (center l) start) (required l cut δ σ))

include odd row in
theorem pull_reach {p : Source m} (h : acts (pull p) cut) :
    dist (cell l m (center l) start) (O.base p.1) ≤ cut := by
  have d := Row.range (projection l m) row p h
  rwa [AxialCopies.root_cell odd] at d

include odd row safe in
theorem pull_clear {p : Source m} (h : acts (pull p) cut) :
    Safe V δ (O.base p.1) (↑(cut/l)+1) ∧ Safe V δ (O.base p.1) (inspect δ σ + 3) := by
  have u := pull_reach odd row h
  exact ⟨safe.move (add_le_add u (le_max_left _ _)),safe.move (add_le_add u (le_max_right _ _))⟩

include hδ hσ out odd row safe in
theorem selected_pull (Y : Config m) (c : Fin 3) :
    block pull cut c (copied l (center l) Y)
      (fun p j => O.mask δ σ V p * O.energy cut Y p j) =
    block pull cut c (copied l (center l) Y) (O.energy cut Y) := by
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases e : acts (pull p) cut
  · have a : O.mask δ σ V p = 1 := mask_one hδ hσ out (pull_clear odd row safe e).2 p.2
    simp only [a,one_mul]
  rw [absent e,zero_mul,zero_mul]

end
end XuGap.SourceWeights
#print axioms XuGap.SourceWeights.required
#print axioms XuGap.SourceWeights.pull_reach
#print axioms XuGap.SourceWeights.pull_clear
#print axioms XuGap.SourceWeights.selected_pull
