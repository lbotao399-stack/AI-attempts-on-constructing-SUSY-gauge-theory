import SourceWeights.Safe

/-! All candidates in the actual channel pass when the stated flag neighborhood is clear. This compares values on the closed good domain and differentiates no selector. -/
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

variable (safe : Safe V δ (O.base p₀) (inspect δ σ + 3))

omit [NeZero l] in
include hδ hσ out safe in
theorem selector : O.test δ σ V p₀ := by
  intro q
  by_cases e : inspect δ σ ≤ O.separation p₀ q
  · exact (radius_bound V _).trans (automatic hδ hσ e)
  have w : dist (O.base p₀) q.1 ≤ inspect δ σ + 3 := by
    refine (triangle _ (O.base q) _).trans ?_
    linarith only [out.places p₀ q,base_near out q,not_le.mp e]
  exact (radius_good hδ.le (safe _ w)).trans
    (le_mul_of_one_le_right hδ.le
      (Real.one_le_exp (div_nonneg (out.nonneg _ _) hσ.le)))

omit [NeZero l] in
include hδ hσ out safe in
theorem mask_one (j : Fin 2) : O.mask δ σ V (p₀,j) = 1 := by
  classical
  rw [Output.mask]
  split
  · exact unclamped (radius_nn _ _) (radius_good hδ.le (safe _
      ((base_near out p₀).trans (by linarith only [inspect_nn δ σ]))))
  exact if_pos (selector hδ hσ out safe)

include out in
theorem prime_reach (e : acts (O.prime p₀ p₁) cut) :
    dist (O.base p₀) (O.base p₁) ≤ ↑(cut/l) := by
  obtain ⟨d,hd,le⟩ := e
  have h := (out.flat p₀).ends p₁ d hd
  have u : d.route.length ≤ cut/l := by
    rw [Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero (NeZero.ne l)),Nat.mul_comm]
    exact (out.lengths _ _ d hd).trans le
  have z := SignedRows.route_radius d.start d.route
  unfold dist
  change d.start = O.base p₀ ∧ endSigned d.start d.route = O.base p₁ ∧ _ at h
  rw [← h.1,← h.2.1]
  exact Nat.cast_le.mpr (z.trans u)

end
end XuGap.SourceWeights
#print axioms XuGap.SourceWeights.selector
#print axioms XuGap.SourceWeights.mask_one
#print axioms XuGap.SourceWeights.prime_reach
