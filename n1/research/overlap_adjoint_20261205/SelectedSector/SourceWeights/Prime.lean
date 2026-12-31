import SourceWeights.Selector

/-! The transported coarse entry uses the unmasked energy on the selected branch. A surviving lift reaches at most the integer quotient of the fine cutoff by the block length. -/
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

variable (room : Safe V δ (O.base p₀) (↑(cut/l) + 1))

def primeRate (N P : ℕ) (W : ℝ) := rotation N*linkRate N W+coarseRate N P W

include hw in
theorem coarse_le (N P : ℕ) : coarseRate N P W ≤ primeRate N P W :=
  le_add_of_nonneg_left (mul_nonneg (zero_le_one.trans (rotation_one N)) (linkRate_nn hw))

include hw in
theorem primeRate_nn (N P : ℕ) : 0 ≤ primeRate N P W :=
  (coarseRate_nn hw _ _).trans (coarse_le hw _ _)

omit [NeZero l] in
include out room in
theorem initial_good : anchor p₀.1 ∉ AxialCopies.bad V δ :=
  room _ ((base_near out p₀).trans (le_add_of_nonneg_left (Nat.cast_nonneg _)))

include out room in
theorem reached_good (e : acts (O.prime p₀ p₁) cut) :
    anchor p₁.1 ∉ AxialCopies.bad V δ :=
  room _ ((triangle _ (O.base p₁) _).trans (add_le_add (prime_reach out e) (base_near out _)))

include ht lt hw le nn small hρ out room in
theorem prime_jet (N : ℕ) (c : Fin 3) :
    priced N (0:E) (primeRate N P W*tau P o (O.base p₀))
      (t*(charge N P ρ * (3*Z) * size k))
      (fun v => block (O.prime p₀) cut c (left L V t v) (O.curve (left L V t v))) := by
  rw [mul_left_comm t]
  exact Row.vector ht lt (linkRate_nn hw) (identity m) (native ht lt hw le N V) hρ
    (coarseRate_nn hw N P) (mul_nonneg ht (zero_le_one.trans (size_one k))) (out.flat p₀) c
    (F := fun p j v => O.curve (left L V t v) p j)
    fun p e j => word_jet ht lt hw le (out.loop p) nn small (reached_good out room e) N j

end
end XuGap.SourceWeights
#print axioms XuGap.SourceWeights.primeRate
#print axioms XuGap.SourceWeights.coarse_le
#print axioms XuGap.SourceWeights.primeRate_nn
#print axioms XuGap.SourceWeights.initial_good
#print axioms XuGap.SourceWeights.reached_good
#print axioms XuGap.SourceWeights.prime_jet
