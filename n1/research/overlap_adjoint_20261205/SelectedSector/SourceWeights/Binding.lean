import SourceWeights.Estimates

/-! Derive the joint estimates on the actual extension of the predictor and the fixed selector record. The central threshold is the flag threshold used for the primed vector. -/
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
    {frame : H → Link m → Site (l*m) → SU2}

def moving (a : Geometry H l m S T J K I) (G : Kernels H l m)
    (live : Finset (Link (l*m))) (frame : H → Link m → Site (l*m) → SU2)
    (F C cut : ℕ) (w t δ σ : ℝ) (V : Config m)
    (L : Link m → E →L[ℝ] (Fin 3 → ℝ)) (v : E) :=
  LocalRows.data a live frame F C w
    (G.fixed cut δ σ V (left L V t v)) (left L V t v)


include ad bs sq margin costs hδ hσ lt hw le in
theorem bind (localRows : LocalRows.Bounds N a (liveLinks l m (center l) seeds tree r₀)
    (moving a G (liveLinks l m (center l) seeds tree r₀) frame F C cut w t δ σ V L)
    P o t D A B) :
    Estimates N a (liveLinks l m (center l) seeds tree r₀)
      (moving a G (liveLinks l m (center l) seeds tree r₀) frame F C cut w t δ σ V L)
      P B₀ o t W D A B ρ Z k := by
  let live := liveLinks l m (center l) seeds tree r₀
  let Y := moving a G live frame F C cut w t δ σ V L
  have agree (v : E) : (Y v).ell = ell G.fine cut (left L V t v) :=
    costs.fine.agree frame rfl
  refine ⟨localRows,costs.pos,hw,costs.large,?_,?_,?_⟩
  · intro i
    refine ⟨G.channel i,Real.sqrt (G.direct i),Real.sqrt (G.noise i),costs.channel i,?_,?_,
      fun v => ⟨rfl,rfl,rfl⟩⟩
    · rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]; exact costs.direct i
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]; exact costs.noise i
  · intro i q j c take
    exact ⟨v_jet lt hw le ad sq margin take costs hδ hσ N c,
      transported_source hw le costs.pos localRows sq take costs.fine agree,
      transported_linear hw le costs.pos localRows sq take costs.fine agree⟩
  intro i e c take
  exact ⟨z_jet lt hw le ad bs margin take costs hδ hσ N c,
    fun z far => noise_outside ad bs localRows z far c⟩

end
end XuGap.SourceWeights
#print axioms XuGap.SourceWeights.moving
#print axioms XuGap.SourceWeights.bind
