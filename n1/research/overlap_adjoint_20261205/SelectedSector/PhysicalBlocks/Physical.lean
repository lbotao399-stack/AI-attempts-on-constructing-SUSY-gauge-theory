import PhysicalBlocks.All

/-! The projected metric and direction weight are constant on the three colors. Restrict to whole links and specialize to the true periodic midpoint windows. -/
namespace XuGap.PhysicalBlocks
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01
open AxialCopies (center)
open LocalRows (tau)
open ColumnWeights (Precision project)
open WeightedWindows (windowRate shell budget)
open PhysicalWindows (Coordinate distance roster)
open Filter Topology
open scoped ContDiff

variable {l m : ℕ} [NeZero l] [NeZero m] {p N : ℕ}
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {o : ActualNativeFaceSelectorBall851.Site m} {u : E}
    {t D T P ρ μ M r : ℝ}
    {U V : E → Matrix (Coordinate (l*m)) (Coordinate (l*m)) ℝ}
    {a b : E → Coordinate (l*m) → ℝ} {L : Matrix (Coordinate (l*m)) (Coordinate (l*m)) ℝ}
    (h : Precision N u t D (fun z => tau p o (project z)) (distance l m (center l)) ρ μ M P T U a L)
    (eq : U =ᶠ[𝓝 u] V) (same : a =ᶠ[𝓝 u] b)

def atLink (l m p : ℕ) [NeZero l] [NeZero m]
    (o : ActualNativeFaceSelectorBall851.Site m) (x : Link (l*m)) :=
  tau p o (project (l := l) (x,0))

def linkDist (l m : ℕ) [NeZero l] [NeZero m] (x y : Link (l*m)) :=
  distance l m (center l) (x,0) (y,0)

def Results (l m N p : ℕ) [NeZero l] [NeZero m] (o : ActualNativeFaceSelectorBall851.Site m)
    (u : E) (t D ρ μ M P T : ℝ) (V : E → Matrix (Coordinate (l*m)) (Coordinate (l*m)) ℝ)
    (b : E → Coordinate (l*m) → ℝ) : Prop :=
  let τ := atLink l m p o
  let d := linkDist l m
  let σ := windowRate ρ μ M P
  let C := SourceWeights.moment σ (p*N)
  Interval N u t D τ d ρ μ M P T V b ∧
  (∀ {Y : Type} [Fintype Y] [DecidableEq Y] (e : Y ↪ Link (l*m)),
    Interval N u t D (τ ∘ e) (fun i j => d (e i) (e j)) ρ μ M P T
      (fun w => (V w).submatrix (colors e) (colors e)) (fun w => b w ∘ colors e)) ∧
  (∀ r, ∀ hr : PhysicalWindows.radius l ρ μ M ≤ r,
    Estimates N u t D τ d σ (r/25) M P T C (budget N ρ μ M P (shell l ρ μ M P) C)
      (WindowJets.ceiling (PhysicalWindows.decay ρ μ M M) (r/25) M
        (PhysicalWindows.absolute l ρ μ M)) V b
      (roster l m r (by linarith [PhysicalWindows.threshold_le hr])))

include h eq same in
theorem physical (pos : ∀ w, (U w).PosDef) :
    Results l m N p o u t D ρ μ M P T V b := by
  refine ⟨interval (τ := atLink l m p o) (d := linkDist l m) h eq same,?_,?_⟩
  · intro Y _ _ e
    exact compressed (τ := atLink l m p o) (d := linkDist l m) h eq same e
  intro r hr
  exact estimates (τ := atLink l m p o) (d := linkDist l m) h
    (WeightedWindows.physical h pos hr) eq same

end
end XuGap.PhysicalBlocks
#print axioms XuGap.PhysicalBlocks.atLink
#print axioms XuGap.PhysicalBlocks.linkDist
#print axioms XuGap.PhysicalBlocks.Results
#print axioms XuGap.PhysicalBlocks.physical
