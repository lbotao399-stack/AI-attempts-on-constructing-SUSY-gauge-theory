import SourceWeights.Kernels

/-! For every retained coordinate the fixed-record extension equals the unmasked two-factor composition on all moving configurations. At the center the fixed record gives the actual selected expression. -/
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

variable {G : Kernels H l m}
    (costs : Costs a G cut ρ Z) (hδ : 0 < δ) (hσ : 0 < σ)

include ad sq margin fine costs hδ hσ in
theorem fixed_v (U : Config m) (u : Fin 3) :
    (G.fixed cut δ σ V U).v i q j u = (G.good cut U).v i q j u :=
  selected_pull hδ hσ (costs.prime i) ad.odd (costs.fineMap i q j)
    (fine_safe ad sq margin fine) U u

include ad bs margin noise costs hδ hσ in
theorem fixed_z (U : Config m) (u : Fin 3) :
    (G.fixed cut δ σ V U).z i e u = (G.good cut U).z i e u :=
  selected_pull hδ hσ (costs.prime i) ad.odd (costs.noiseMap i e)
    (noise_safe ad bs margin noise) U u

include ad sq margin fine costs hδ hσ in
theorem actual_v (u : Fin 3) :
    (G.actual cut δ σ V).v i q j u = (G.good cut V).v i q j u :=
  fixed_v ad sq margin fine costs hδ hσ V u

include ad bs margin noise costs hδ hσ in
theorem actual_z (u : Fin 3) :
    (G.actual cut δ σ V).z i e u = (G.good cut V).z i e u :=
  fixed_z ad bs margin noise costs hδ hσ V u

end
end XuGap.SourceWeights
#print axioms XuGap.SourceWeights.fixed_v
#print axioms XuGap.SourceWeights.fixed_z
#print axioms XuGap.SourceWeights.actual_v
#print axioms XuGap.SourceWeights.actual_z
