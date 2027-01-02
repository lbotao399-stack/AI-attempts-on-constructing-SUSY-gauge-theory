import MovingWindows.Supply

/-! Uniformity in the projected set, selected marginal and protected domain. The score rate uses only the cover, dimensions, scalar estimates and effective coupling. -/
namespace XuGap.MovingWindows
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 Matrix Filter Topology
open PhysicalWindows (Coordinate cell distance radius roster)
open ActualPhysicalWindowResidual851
open ColumnWeights (project)
open WeightedWindows (windowRate shell budget)
open LocalRows (tau tau_nn)
open AxialCopies (bond)
open OrderedLinks (ordered slots Actual)
open HeldChart (speed physical_motion domain argument haar)
open SourceWeights (moment)
open scoped Matrix.Norms.Operator ContDiff
variable {m l n N P : ℕ} [NeZero m] [NeZero l] {t t₀ W L D K ρ μ M B T R g : ℝ}
    {o : ActualNativeFaceSelectorBall851.Site m}
    {V : Config m} {h : Fin n → Link m → Fin 3 → ℝ}
    {J I : Type} [Fintype J] [Fintype I] [DecidableEq I] [DecidableEq J]
    (links : J ↪ Link (l*m)) (loc : I ↪ Coordinate (l*m)) (order : J × Fin 3 ≃ I)
    (s : Finset J) {β : ℂ}
    {Y : Config m → Matrix (Coordinate (l*m)) (Coordinate (l*m)) ℝ}
    {a : Config m → Coordinate (l*m) → ℝ}
    {O : NativeWindowRoster (Coordinate (l*m))}
    {U : (Fin n → ℝ) → Matrix (Coordinate (l*m)) (Coordinate (l*m)) ℝ}
    {j : (Fin n → ℝ) → Coordinate (l*m) → ℝ}
    (same : ∀ i k, loc (order (i,k)) = (links i,k))
    (bound : ∀ i, tau P o (project (loc i)) ≤ L)

variable {S : Set (I → ℝ)} {C E₀ : ℝ}
    {A : (Fin n → ℝ) → Matrix I I ℝ} {b : (Fin n → ℝ) → J → Fin 3 → ℝ}
    (ht : 0 < t) (lt : t ≤ 1) (hw : 0 ≤ W) (hl : 0 ≤ L) (le : n ≤ N)
    (scale : t₀ ≤ t*W) (hz : ∀ i e, ‖h i e‖ ≤ t₀*tau P o e.1)
    (hg : 0 < g) (hb : 0 < β.re) (h0 : HeldChart.Control N E₀)

open OccupiedCover
open RatioDerivatives (Charts)

def Stage (l m N P : ℕ) [NeZero l] [NeZero m] (V : Config m) (t t₀ W D ρ μ M B T : ℝ)
    (Y : Config m → Matrix (Coordinate (l*m)) (Coordinate (l*m)) ℝ)
    (a : Config m → Coordinate (l*m) → ℝ) : Prop :=
  ∀ E₀, HeldChart.Control N E₀ →
    ∀ (r : ℕ) (hr : radius l ρ μ M ≤ r) (g : ℝ) (β : ℂ), 0 < g → 0 < β.re →
    let O := roster l m r (by linarith [PhysicalWindows.threshold_le hr])
    let C := moment (windowRate ρ μ M B) (P*N)
    ∀ {J I : Type} [Fintype J] [Fintype I] [DecidableEq I] [DecidableEq J]
      (links : J ↪ Link (l*m)) (loc : I ↪ Coordinate (l*m)) (order : J × Fin 3 ≃ I)
      (s : Finset J), (∀ i k, loc (order (i,k)) = (links i,k)) →
    ∀ (X : Finset (ActualNativeFaceSelectorBall851.Site m)),
      (∀ i, cell l m (AxialCopies.center l) (loc i) ∈ X) →
      let d := coverNumber r X
      3*s.card ≤ Fintype.card I ∧ Fintype.card I ≤ d*(2*r+1)^4*(l^4*4*3) ∧
      ∀ (n : ℕ), n ≤ N → ∀ o ∈ X, ∀ (h : Fin n → Link m → Fin 3 → ℝ),
        (∀ i e, ‖h i e‖ ≤ t₀*tau P o e.1) → ∀ S : Set (I → ℝ),
        domain order s V (blocks Y a O loc order) g S →
        Supply links loc order s N t g W D (span P r d) C (amplitude l N P ρ μ M B)
          M T E₀ V h β Y a O S

include ht lt hw scale in
theorem stage (u : Charts l m N P V t t₀ D ρ μ M B T Y a) :
    Stage l m N P V t t₀ W D ρ μ M B T Y a := by
  intro E₀ h0 r hr g β hg hb O C J I _ _ _ _ links loc order s same X region d
  refine ⟨held_dimension order s,dimension loc region r,?_⟩
  intro n le o ho h hz S dom
  have hl : 0 ≤ span P r d := by unfold span; positivity
  exact supply links loc order s same (weights loc region ho P r) ht lt hw hl le scale hz hg hb h0
    (u n le o h hz) hr dom

end
end XuGap.MovingWindows
#print axioms XuGap.MovingWindows.Stage
#print axioms XuGap.MovingWindows.stage
