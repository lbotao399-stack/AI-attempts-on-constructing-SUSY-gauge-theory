import OrderedLinks.Windows

/-! Keep the physical midpoint roster and all three colors on every principal domain. -/
namespace XuGap.OrderedLinks
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01
open PhysicalBlocks (atLink linkDist colors)
open ColumnWeights (project)
open WeightedWindows (windowRate shell budget)
open PhysicalWindows (Coordinate distance roster)
open Filter Topology
open scoped ContDiff

variable {l m : ℕ} [NeZero l] [NeZero m] {n N P : ℕ}
    {o : ActualNativeFaceSelectorBall851.Site m}
    {t D T B ρ μ M : ℝ}
    {Y : Config m → Matrix (Coordinate (l*m)) (Coordinate (l*m)) ℝ}
    {a : Config m → Coordinate (l*m) → ℝ} {V : Config m}
    {h : Fin n → Link m → Fin 3 → ℝ}

def Results (l m N P : ℕ) [NeZero l] [NeZero m] (o : ActualNativeFaceSelectorBall851.Site m)
    (V : Config m) (t : ℝ) (h : Fin n → Link m → Fin 3 → ℝ)
    (D ρ μ M B T : ℝ) (Y : Config m → Matrix (Coordinate (l*m)) (Coordinate (l*m)) ℝ)
    (a : Config m → Coordinate (l*m) → ℝ) : Prop :=
  let τ := atLink l m P o
  let d := linkDist l m
  let σ := windowRate ρ μ M B
  let C := SourceWeights.moment σ (P*N)
  Interval V t h D τ d ρ μ M B T Y a ∧
  (∀ {I : Type} [Fintype I] [DecidableEq I] (f : I ↪ Link (l*m)),
    Interval V t h D (τ ∘ f) (fun i j => d (f i) (f j)) ρ μ M B T
      (fun Z => (Y Z).submatrix (colors f) (colors f)) (fun Z => a Z ∘ colors f)) ∧
  (∀ r, ∀ hr : PhysicalWindows.radius l ρ μ M ≤ r,
    Estimates N V t h D τ d σ (r/25) M B T C (budget N ρ μ M B (shell l ρ μ M B) C)
      (WindowJets.ceiling (PhysicalWindows.decay ρ μ M M) (r/25) M
        (PhysicalWindows.absolute l ρ μ M)) Y a
      (roster l m r (by linarith [PhysicalWindows.threshold_le hr])))

theorem all_orders (le : n ≤ N)
    (u : Actual l m N P o t D ρ μ M B T (Y ∘ ordered (slots h) V t)
      (a ∘ ordered (slots h) V t)) : Results l m N P o V t h D ρ μ M B T Y a := by
  obtain ⟨_,_,_,e,g,pos,p⟩ := u
  refine ⟨interval (τ := atLink l m P o) (d := linkDist l m) p e g le,?_,?_⟩
  · intro I _ _ f
    exact compressed (τ := atLink l m P o) (d := linkDist l m) p e g le f
  intro r hr
  exact estimates (τ := atLink l m P o) (d := linkDist l m) p
    (WeightedWindows.physical p pos hr) e g le

end
end XuGap.OrderedLinks
#print axioms XuGap.OrderedLinks.Results
#print axioms XuGap.OrderedLinks.all_orders
