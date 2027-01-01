import TargetGenerationWords.Nested

/-! Before passage to the quotient, use the original reflection at the right of a word. Any one section of the projection works, including a section with no equivariance. -/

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
def rawPair (X : RawArray p N Z) (σ : V → X.R) (u v : Word V) : Word X.R :=
  (v.map fun e => (σ e.1,e.2)) ++
    (u.map fun e => (X.θ • σ e.1,mirrorT 3 e.2)).reverse

theorem pair_projects (r : ∀ v, π (σ v) = v) (st : ∀ x, π (X.θ • x) = o.star (π x))
    (u v : Word V) :
    ((rawPair X σ u v).map fun e => (π e.1,e.2)) = v ++ rf o u := by
  simp [rawPair,List.map_reverse,rf,Function.comp_def,st,r]

theorem unproject {α γ : Type} (g : α → γ) (w : Word α)
    (h : Disjoined (w.map fun e => (g e.1,e.2))) : Disjoined w := by
  obtain ⟨c,b⟩ := h
  rw [List.pairwise_map] at b
  exact ⟨fun e he => c _ (List.mem_map_of_mem he),b⟩

theorem pair_disjoint (r : ∀ v, π (σ v) = v) (st : ∀ x, π (X.θ • x) = o.star (π x))
    {u v : Word V} (a : future u) (b : future v) : Disjoined (rawPair X σ u v) := by
  apply unproject π
  rw [pair_projects r st]
  exact join b (to_past _ a)

theorem pair_value (h : PeriodicLaws o d T) (l : Limits T W')
    (r : ∀ v, π (σ v) = v) (st : ∀ x, π (X.θ • x) = o.star (π x))
    (hl : ∀ w : Word X.R, Disjoined w → W' (w.map fun e => (π e.1,e.2)) = W w)
    {u v : Word V} (a : future u) (b : future v) :
    W (rawPair X σ u v) = W' (thetaPlus o u ++ v) := by
  rw [← hl _ (pair_disjoint r st a b),pair_projects r st,future_entry h l a b]

end
end TargetGenerationWords

#print axioms TargetGenerationWords.rawPair
#print axioms TargetGenerationWords.pair_projects
#print axioms TargetGenerationWords.unproject
#print axioms TargetGenerationWords.pair_disjoint
#print axioms TargetGenerationWords.pair_value
