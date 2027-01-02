import SourceWeights.Coarse

/-! Every positive derivative of the four-step word pays the coupling, while the flag bound pays for order zero. Only the weights at the corner and those four links occur. -/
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

def coarseRate (N P : ℕ) (W : ℝ) :=
  LocalRows.squareCost N (LocalRows.linkCost N) * (W * 3^P)

include hw in
theorem coarseRate_nn (N P : ℕ) : 0 ≤ coarseRate N P W :=
  mul_nonneg (zero_le_one.trans (LocalRows.lift_one _ _ _)) (by positivity)

include hw le orient in
theorem coarse_local {e : Link m} (he : e ∈ PatchGap.possible path) :
    ‖L e‖ ≤ W*3^P*tau P o (corner p₀ path) := by
  have a := LocalRows.nearby hw le (b := e) (coarse_reach orient he)
  rw [LocalRows.scale,← mul_assoc] at a
  norm_num at a
  exact a

include ht lt hw le orient nn small clear in
theorem word_jet (N : ℕ) (c : Fin 3) :
    priced N (0:E) (coarseRate N P W*tau P o (corner p₀ path)) (t*size k)
      (fun v => coord c (word (left L V t v) path)) := by
  have hd' : 0 ≤ W*3^P*tau P o (corner p₀ path) := mul_nonneg (by positivity) tau_nn
  have p := LocalRows.local_word (V := left L V t) ht lt hd' orient.length
    (LocalRows.link_large N) (fun e he =>
      LocalRows.single N V ht lt hd' (coarse_local hw le orient he)) c
  rw [coarseRate,mul_assoc _ (W*3^P)]
  refine p.small ht hd' (size_one _) ?_
  rw [HeldChart.left_center]
  exact zero_order ht orient nn small clear c

end
end XuGap.SourceWeights
#print axioms XuGap.SourceWeights.coarseRate
#print axioms XuGap.SourceWeights.coarseRate_nn
#print axioms XuGap.SourceWeights.coarse_local
#print axioms XuGap.SourceWeights.word_jet
