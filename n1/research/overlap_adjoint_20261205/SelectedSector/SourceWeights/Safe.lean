import SourceWeights.Output

/-! Measure absence of output flags by the actual inspection radius. The far selector inequality follows from the group diameter, with equality allowed at both tests. -/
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

def Safe (V : Config m) (δ : ℝ) (y : Site m) (A : ℝ) :=
  ∀ b, dist y b ≤ A → anchor b ∉ AxialCopies.bad V δ

theorem Safe.move (h : Safe V δ y A) (d : dist y b + B ≤ A) :
    Safe V δ b B := fun z hz => h z ((triangle y b z).trans
      ((add_le_add le_rfl hz).trans d))

theorem Safe.weaken (h : Safe V δ y A) (d : B ≤ A) :
    Safe V δ y B := fun z hz => h z (hz.trans d)

def inspect (δ σ : ℝ) : ℝ := ⌈Real.log (2/δ) * σ⌉₊

theorem inspect_nn (δ σ : ℝ) : 0 ≤ inspect δ σ := Nat.cast_nonneg _

include hδ hσ in
theorem automatic (far : inspect δ σ ≤ β) :
    2 ≤ δ*Real.exp (β / σ) := by
  rw [mul_comm,← div_le_iff₀ hδ,← Real.log_le_iff_le_exp (by positivity),le_div_iff₀ hσ]
  exact (Nat.le_ceil _).trans far

theorem radius_nn (V : Config m) (p : Plaquette m) : 0 ≤ radius V p := by
  unfold radius chord
  exact Real.sqrt_nonneg _

theorem unclamped {a : ℝ} (lo : 0 ≤ a) (hi : a ≤ δ) : clamp δ a = 1 := by
  rw [clamp]
  split
  · rfl
  next h => exact min_eq_left ((one_le_div (lt_of_le_of_ne lo (Ne.symm h))).mpr hi)

omit [NeZero l] in
include out in
theorem base_near (p : Plaquette m) : dist (O.base p) p.1 ≤ 1 := by
  rw [dist_swap,dist]
  exact_mod_cast at_corner (out.loop p)

end
end XuGap.SourceWeights
#print axioms XuGap.SourceWeights.Safe
#print axioms XuGap.SourceWeights.Safe.move
#print axioms XuGap.SourceWeights.Safe.weaken
#print axioms XuGap.SourceWeights.inspect
#print axioms XuGap.SourceWeights.inspect_nn
#print axioms XuGap.SourceWeights.automatic
#print axioms XuGap.SourceWeights.radius_nn
#print axioms XuGap.SourceWeights.unclamped
#print axioms XuGap.SourceWeights.base_near
