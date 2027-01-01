import TargetGenerationWords.Replace

/-! Supply the approximated field of TargetBareDifferences.Readings on any of the original selected arrays. Only bare labels need be spanned modulo full disjoint word nullity. -/

namespace TargetGenerationWords
noncomputable section
open Matrix Paper TargetReconstruction Filter Topology
open TargetProductBridge
open TargetBareDifferences (moves lifts choose_pair action move_lift)
open scoped SchwartzMap ContDiff
variable {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+} {Z : ℕ → ℕ → Matrix Field Field ℂ}
  {X : RawArray p N Z} {ι : Bare →ₗ[ℂ] X.R} {mix : ℕ → ℕ → Bare →ₗ[ℂ] Bare}
  {ref : (Field → ℂ) →ₗ[ℂ] Bare} {c : SU2 → ℝ} {β : ℕ → ℕ → ℝ}
  {V : Type} [AddCommGroup V] [Module ℂ V] {π : X.R →ₗ[ℂ] V}
variable {φ ψ : ℕ → ℕ} {S : ℕ → Word X.R → ℂ} {W : Word X.R → ℂ} {W' : Word V → ℂ}
open TargetReconstruction.Periodic TargetReconstruction.Periodic.Energy
open TargetReconstruction.Periodic.WordN
open scoped ComplexConjugate
variable {σ : V → X.R} {o : Ops V} {d : ℕ → ℝ} {T : ℕ → Word V → ℂ}
variable {A : ℕ → Set V} {f : Test} {U : Set Space} {v : V}
theorem change_section
    (h : PeriodicLaws o d T) (l : Limits T W')
    (hp : Tendsto (fun m => p (ψ m)) atTop atTop)
    (hS : X.CutoffLimit c β φ S) (hW : PeriodLimit ψ S W)
    (r : ∀ v, π (σ v) = v) (st : ∀ x, π (X.θ • x) = o.star (π x))
    (hl : ∀ w : Word X.R, Disjoined w → W' (w.map fun e => (π e.1,e.2)) = W w)
    {τ : V → X.R} (s : ∀ v, π (τ v) = v) :
    cutoffEstimate X c β φ ψ σ A ↔ cutoffEstimate X c β φ ψ τ A :=
  (cutoff_iff h l hp hS hW r st hl).trans (cutoff_iff h l hp hS hW s st hl).symm

theorem on_selected
    (h : IsBare X mix ι) (null : NullReference X ι c β ref) (B : BareCentralDiff p N mix)
    (hc : IsCutoff c) (hp : ∀ m, 0 < p m)
    (hN : ∀ m, Tendsto (fun n => (N m n : ℝ)) atTop atTop)
    (hp' : Tendsto p atTop atTop)
    (cells : ∃ ℓ > 0, ∀ᶠ m in atTop, ∃ H : ℕ, p m = 2 * H * ℓ)
    (hφ : StrictMono φ) (hψ : StrictMono ψ)
    (hS : X.CutoffLimit c β φ S) (hW : PeriodLimit ψ S W) (laws : X.Laws S)
    (o : Ops V) (j : (Field → ℂ) →ₗ[ℂ] V) (onto : Function.Surjective π)
    (ker : ∀ (g : X.E) r, π r = 0 → π (g • r) = 0)
    (rot : ∀ A B : SL2, RightAngle A B → ∀ r, π (X.turn (A,B) • r) = o.rot (A,B) (π r))
    (star : ∀ r, π (X.θ • r) = o.star (π r))
    (label : ∀ u, π (X.b u) = timed j u)
    (faithful : ∀ u, timed j u = 0 → X.b u = 0)
    (hl : ∀ w : Word X.R, Disjoined w → W' (w.map fun e => (π e.1, e.2)) = W w)

    (M : Submodule ℂ V) (A : ℕ → Set V) (base : ∀ k < 10, A k ⊆ M)
    (s : V →ₗ[ℂ] TargetBareDifferences.Pair) (hs : lifts X ι π s)
    (all : ∀ y, ∃ x ∈ jetSpan (action π ι ref B.D s) A, NullOn W' ⊤ (π (ι y) - x))
    (σ : V → X.R) (r : ∀ v, π (σ v) = v) (est : cutoffEstimate X c β φ ψ σ A) :
    Approximated W' M := by
  obtain ⟨C,per,lim⟩ := projected hc hp hN hp' cells hφ hψ hS hW laws o j onto ker rot star
    label faithful hl
  have move := move_lift h null B hc hp hN hp' hφ hψ hS hW hl hs
  have t := target_null (ψ := ψ) null (hp'.comp hψ.tendsto_atTop) hφ hS hW r hl
  have b := from_bare h onto (TargetGenerationWords.laws per lim) t all
  have e := (cutoff_iff (p := p) (ψ := ψ) per lim (hp'.comp hψ.tendsto_atTop) hS hW r star hl).mp est
  exact schedule per lim move b base e

theorem on_selected_span
    (h : IsBare X mix ι) (null : NullReference X ι c β ref) (B : BareCentralDiff p N mix)
    (hc : IsCutoff c) (hp : ∀ m, 0 < p m)
    (hN : ∀ m, Tendsto (fun n => (N m n : ℝ)) atTop atTop)
    (hp' : Tendsto p atTop atTop)
    (cells : ∃ ℓ > 0, ∀ᶠ m in atTop, ∃ H : ℕ, p m = 2 * H * ℓ)
    (hφ : StrictMono φ) (hψ : StrictMono ψ)
    (hS : X.CutoffLimit c β φ S) (hW : PeriodLimit ψ S W) (laws : X.Laws S)
    (o : Ops V) (j : (Field → ℂ) →ₗ[ℂ] V) (onto : Function.Surjective π)
    (ker : ∀ (g : X.E) r, π r = 0 → π (g • r) = 0)
    (rot : ∀ A B : SL2, RightAngle A B → ∀ r, π (X.turn (A,B) • r) = o.rot (A,B) (π r))
    (star : ∀ r, π (X.θ • r) = o.star (π r))
    (label : ∀ u, π (X.b u) = timed j u)
    (faithful : ∀ u, timed j u = 0 → X.b u = 0)
    (hl : ∀ w : Word X.R, Disjoined w → W' (w.map fun e => (π e.1, e.2)) = W w)

    (M : Submodule ℂ V) (A : ℕ → Set V) (base : ∀ k < 10, A k ⊆ M)
    (s : V →ₗ[ℂ] TargetBareDifferences.Pair) (hs : lifts X ι π s)
    (all : ∀ y, π (ι y) ∈ jetSpan (action π ι ref B.D s) A)
    (est : cutoffEstimate X c β φ ψ (fun v => X.b (s v).1 + ι (s v).2) A) :
    Approximated W' M := by
  have a := TargetBareDifferences.ordered_linear hc hp hp' hψ hS hW hl onto
  refine on_selected h null B hc hp hN hp' cells hφ hψ hS hW laws o j onto ker rot star label
    faithful hl M A base s hs (fun y => ⟨_,all y,?_⟩) _ hs est
  intro u w f _ hu
  obtain ⟨L,e⟩ := a u w f _ hu
  rw [← e,sub_self,map_zero]

end
end TargetGenerationWords

#print axioms TargetGenerationWords.change_section
#print axioms TargetGenerationWords.on_selected
#print axioms TargetGenerationWords.on_selected_span
