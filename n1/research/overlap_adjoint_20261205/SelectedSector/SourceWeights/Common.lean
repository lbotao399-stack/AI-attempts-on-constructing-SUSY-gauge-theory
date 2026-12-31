import SourceWeights.Binding

/-! Choose the local gauges once. The center is the literal selected expression with clamp and selector. The common extension for fixed geometry uses their recorded answers and the same lifted paths at every order. -/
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

variable {G : Kernels H l m} {σ : ℝ}
variable (ad : Admitted a (G.actual cut δ σ V) V seeds h F C R B₀ s t δ r₀ k)
    (bs : Bonds a F C R s) (sq : Squares a M) {u : Link (l*m)}

variable [Fintype H] (margin : max ((M:ℝ)+2) ((B₀:ℝ)+1) + required l cut δ σ ≤ 10*r₀)
    (fine : (i,Sum.inl (q,j,c)) ∈ parents (liveLinks l m (center l) seeds tree r₀) (potential a.read))
    (noise : (i,Sum.inr (e,c)) ∈ parents (liveLinks l m (center l) seeds tree r₀) (potential a.read))

variable (costs : Costs a G cut ρ Z) (hδ : 0 < δ) (hσ : 0 < σ)
open AxialCopies (slopeCap)
open LocalRows (rate ceiling linkCost amplitude)

include ad bs sq margin costs hδ hσ lt in
theorem common (room : (↑(2*M+1):ℝ) ≤ 10*r₀) (tree : Finset (Link (l*m))) :
    let live := liveLinks l m (center l) seeds tree r₀
    let v := slopeCap B₀ F C k s
    ∃ frame, ∀ (N P : ℕ) (o : ActualNativeFaceSelectorBall851.Site m)
      (W : ℝ) (L : Link m → E →L[ℝ] (Fin 3 → ℝ)),
      0 ≤ W → (∀ e, ‖L e‖ ≤ W*tau P o e.1) →
      let X := moving a G live frame F C cut v t δ σ V L
      X 0 = entries a (G.actual cut δ σ V) V ∧
      X =ᶠ[𝓝 0] (fun y => entries a (G.fixed cut δ σ V (left L V t y)) (left L V t y)) ∧
      Estimates N a live X P B₀ o t W (rate N F C B₀ P v W s)
        (ceiling N F C (linkCost N) v s) (amplitude B₀ F C k s) ρ Z k := by
  obtain ⟨frame,_,p⟩ := LocalRows.joint (E := E) ad bs sq room lt tree
  refine ⟨frame,fun N P o W L hw le => ?_⟩
  obtain ⟨centered,germ,localRows⟩ :=
    p N P o W L (fun y => G.fixed cut δ σ V (left L V t y)) hw le
  rw [HeldChart.left_center,Kernels.center] at centered
  exact ⟨centered,germ,bind lt hw le ad bs sq margin costs hδ hσ localRows⟩

end
end XuGap.SourceWeights
#print axioms XuGap.SourceWeights.common
