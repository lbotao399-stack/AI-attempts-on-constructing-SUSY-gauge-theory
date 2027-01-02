import TargetThinGroups.Weighted

/-! Order of choices in (19)–(25). Fix the starting scale before q. Costs of the finitely many earlier steps may depend on that scale. -/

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
theorem estimate (hc : IsCutoff c) (hS : X.CutoffLimit c β φ S) (hW : PeriodLimit ψ S W)
    (per : PeriodicLaws o (fun m => p (ψ m)) T) (lim : Limits T W')
    (right : ∀ v, π (σ v) = v) (st : ∀ x, π (X.θ • x) = o.star (π x))
    (hl : ∀ w : Word X.R, Disjoined w → W' (w.map fun e => (π e.1,e.2)) = W w)
    (g : growth x₀ M) (t : ∀ᶠ i in atTop, 3 * M i ≤ M (i+1))
    (h : k ≤ 4) (a : 0 < F) (hd : 0 ≤ D₀) (hc₀ : 0 < c₀)
    (hb : 0 ≤ B) (hC : 1 ≤ C) :
    ∀ᶠ j in atTop, ∀ (b₀ b₁ b₂ U : ℝ), 0 ≤ b₁ → 0 ≤ b₂ → 0 ≤ U →
    ∀ᶠ q in atTop, ∀ D : SumOf V, (∀ e ∈ D, future e.2) →
      (∃ᶠ i in atTop, weighted X c β φ ψ S o T σ D i k l D₀ c₀ K B C
        (slow F (x₀ q)) b₀ b₁ b₂ M j q w (M q / M j) U) →
      osNorm W' (thetaPlus o) D ≤ M q ^ (-(w+1) + 8/100) := by
  obtain ⟨s,rs⟩ := eventually_atTop.mp t
  obtain ⟨s₀,inRange⟩ := eventually_atTop.1 ((growth_large g).eventually
    (eligible_late hd hc₀ K))
  filter_upwards [enough g le_rfl hd (half_pos hc₀) zero_le_one B, eventually_ge_atTop s,
    eventually_ge_atTop s₀] with j start js js₀
  intro b₀ b₁ b₂ U f z u
  have mj := zero_lt_one.trans_le (start j le_rfl).1.1
  have big : 0 ≤ (2*C+1)*F := by have := zero_le_one.trans hC; positivity
  have step : ∀ i ≥ j, 3 * M i ≤ M (i+1) := fun i hi => rs i (js.trans hi)
  filter_upwards [TargetThinVolume.estimate (l := l) (w := w) (b := cap b₀ b₁ b₂)
    hc hS hW per lim right st hl g h big mj (spectator_bounds hb hC).1 u,
    eventually_ge_atTop j,eventually_eight g a] with q applyq jq p8
  intro D hf hh
  refine applyq D hf (hh.mono fun i h' => ?_)
  rw [← tuned]
  exact to_expansion start (fun i ij => inRange i (js₀.trans ij)) hd hc₀ hb hC step jq p8 f z h'

end
end TargetThinGroups

#print axioms TargetThinGroups.estimate
