import SourceWeights.Transport

/-! Coarse curvature in the oriented color frame, measured at its own corner. Its central value is estimated by the actual coarse flag threshold, including equality. -/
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

def radius (V : Config m) (p : Plaquette m) : ℝ :=
  chord (AxialCopies.face V p.1 p.2.val.1 p.2.val.2)

theorem radius_bound (V : Config m) (p : Plaquette m) : radius V p ≤ 2 :=
  TreeSlice.diameter _

include nn clear in
theorem radius_good : radius V p₀ ≤ δ := AxialCopies.good nn clear _ _

def size (k : ℝ) := max 1 ((∑ c, projectionCost c) * (2 * |k|))

theorem size_one (k : ℝ) : 1 ≤ size k := le_max_left _ _

include ht orient nn small clear in
theorem zero_order (c : Fin 3) :
    ‖coord c (word V path)‖ ≤ t*size k := by
  obtain ⟨g,r,h⟩ := orient.chord_eq V
  have e := (h.le.trans (radius_good nn clear)).trans
    (small.trans (mul_le_mul_of_nonneg_right (le_abs_self _) ht))
  have u : projectionCost c ≤ ∑ i, projectionCost i :=
    Finset.single_le_sum (f := projectionCost) (fun i _ => projection_nn i) (Finset.mem_univ c)
  rw [r,Real.norm_eq_abs]
  refine (AxialCopies.coordinate_bound _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_right _ _) ht)
  rw [mul_left_comm t,mul_comm t,mul_assoc]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left e (by norm_num))
    (projection_nn c)).trans (by
      rw [← mul_assoc (2:ℝ)]
      exact mul_le_mul_of_nonneg_right u (by positivity))

include orient in
theorem coarse_reach {e : Link m} (he : e ∈ PatchGap.possible path) :
    nativeSupDist (anchor (corner p₀ path)) (anchor e.1) ≤ 2 := by
  rw [orient.set] at he
  exact (OccupiedCover.distance_add _ _ _).trans (Nat.add_le_add
    ((OccupiedCover.distance_reverse _ _).trans (at_corner orient))
    (PatchGap.one_away _ he))

end
end XuGap.SourceWeights
#print axioms XuGap.SourceWeights.radius
#print axioms XuGap.SourceWeights.radius_bound
#print axioms XuGap.SourceWeights.radius_good
#print axioms XuGap.SourceWeights.size
#print axioms XuGap.SourceWeights.size_one
#print axioms XuGap.SourceWeights.zero_order
#print axioms XuGap.SourceWeights.coarse_reach
