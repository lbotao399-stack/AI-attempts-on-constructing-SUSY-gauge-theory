import TargetThinGroups.Attach

/-! Fix the actual schedule before choosing the radius, the thin scale, the test and the evaluation histories. Use allocate at the common starting level to supply each root of weighted. -/

namespace TargetThinGroups
noncomputable section
open Matrix Paper TargetReconstruction TargetGenerationWords
open Filter Topology
open scoped ComplexConjugate SchwartzMap ContDiff ComplexOrder
variable {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+} {Z : ℕ → ℕ → Matrix Field Field ℂ}
  {X : RawArray p N Z} {c : SU2 → ℝ} {β : ℕ → ℕ → ℝ}
  {m n : ℕ} {φ ψ : ℕ → ℕ}
variable {V : Type} [AddCommGroup V] [Module ℂ V] {π : X.R →ₗ[ℂ] V} {σ : V → X.R}
  {o : Ops V} {S : ℕ → Word X.R → ℂ} {W : Word X.R → ℂ}
  {T : ℕ → Word V → ℂ} {W' : Word V → ℂ} {D : SumOf V}
open TargetReconstruction.Cells TargetReconstruction.Cells.Board
variable {H : ℕ} [NeZero H] {A : Type} [Finite A]
  {tag : A → Bool} {turn : Fin 4 → A → A} {x y : A}
  {P : (Index → A) → SumOf X.R} {i : ℕ} {κ : ℝ}
open TargetThinQuotient TargetThinVolume
variable {k l : ℕ} {w F B r U b : ℝ} {x₀ M : ℕ → ℝ}
variable {L D₀ c₀ J C P₀ b₀ b₁ b₂ : ℝ} {j q : ℕ}
theorem on_schedule (hc : IsCutoff c) (hS : X.CutoffLimit c β φ S) (hW : PeriodLimit ψ S W)
    (per : PeriodicLaws o (fun m => p (ψ m)) T) (lim : Limits T W')
    (right : ∀ v, π (σ v) = v) (st : ∀ x, π (X.θ • x) = o.star (π x))
    (hl : ∀ w : Word X.R, Disjoined w → W' (w.map fun e => (π e.1,e.2)) = W w)
    {a slopeK : ℝ} {L₀ : ℕ → ℝ}
    (e : spaced M L₀) (center : centered x₀ M a slopeK)
    (slopePos : 0 < slopeK) (ratios : slowRatio x₀ L₀)
    (h : k ≤ 4) (hd : 0 ≤ D₀) (hc₀ : 0 < c₀) (hC : 1 ≤ C) :
    ∀ᶠ j in atTop, regular x₀ M L₀ j ∧
    ∀ (b₀ b₁ b₂ U : ℝ), 0 ≤ b₁ → 0 ≤ b₂ → 0 ≤ U →
    ∀ᶠ q in atTop, ∀ D : SumOf V, (∀ e ∈ D, future e.2) →
      (∃ᶠ i in atTop, weighted X c β φ ψ S o T σ D i k l D₀ c₀ 2 1 C
        (slow 1 (x₀ q)) b₀ b₁ b₂ M j q w (M q / M j) U) →
      osNorm W' (thetaPlus o) D ≤ M q ^ (-(w+1) + 8/100) := by
  have g := centered_growth e center slopePos
  have t : ∀ᶠ i in atTop, 3 * M i ≤ M (i+1) :=
    .of_forall fun i => (spacing_bound e i).2
  exact (regular_tail e center slopePos ratios).and
    (estimate (K := 2) (l := l) (w := w) hc hS hW per lim right st hl g t
      h zero_lt_one hd hc₀ zero_le_one hC)

end
end TargetThinGroups

#print axioms TargetThinGroups.on_schedule
