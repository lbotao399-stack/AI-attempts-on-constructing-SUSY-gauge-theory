import SourceWeights.Reach

/-! One numerical margin for the original selected fine and noise rows, including the complete finite selector and both truncations. No predicate deciding whether a row is selected is pruned. -/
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

variable (ad : Admitted a d V seeds h F C R B₀ s t δ r₀ k)
    (bs : Bonds a F C R s) (sq : Squares a M) {σ : ℝ} {u : Link (l*m)}

variable [Fintype H] (margin : max ((M:ℝ)+2) ((B₀:ℝ)+1) + required l cut δ σ ≤ 10*r₀)
    (fine : (i,Sum.inl (q,j,c)) ∈ parents (liveLinks l m (center l) seeds tree r₀) (potential a.read))
    (noise : (i,Sum.inr (e,c)) ∈ parents (liveLinks l m (center l) seeds tree r₀) (potential a.read))

include ad sq margin fine in
theorem fine_safe : Safe V δ (faceSite a i q) (required l cut δ σ) := by
  obtain ⟨u,he,hv⟩ := PhysicalWindows.selected.mp fine
  exact live_clear ad hv ((fine_reach sq (u := u) (i := i) (q := q) he).trans
    (le_max_left _ _)) margin

include ad bs margin noise in
theorem noise_safe : Safe V δ (cell l m (center l) (AxialCopies.root l (bondSite a i e)))
    (required l cut δ σ) := by
  obtain ⟨u,he,hv⟩ := PhysicalWindows.selected.mp noise
  rw [AxialCopies.root_cell ad.odd]
  exact live_clear ad hv ((bond_reach ad bs (u := u) (i := i) (e := e) he).trans
    (le_max_right _ _)) margin

include ad bs in
theorem noise_outside {live : Finset (Link (l*m))}
    (bnd : LocalRows.Bounds N a live X P o t D A B) (z : Coordinate (l*m))
    (outside : ¬dist (bondSite a i e) (cell l m (center l) z.1.1) ≤ (B₀:ℝ)+1)
    (c : Fin 3) (v : E) : (X v).Q i e c z = 0 :=
  (bnd.support v).noise _ _ _ _ fun e => outside (bond_reach ad bs e)

end
end XuGap.SourceWeights
#print axioms XuGap.SourceWeights.fine_safe
#print axioms XuGap.SourceWeights.noise_safe
#print axioms XuGap.SourceWeights.noise_outside
