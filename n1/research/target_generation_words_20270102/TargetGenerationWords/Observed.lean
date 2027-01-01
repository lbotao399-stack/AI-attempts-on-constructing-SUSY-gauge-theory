import TargetGenerationWords.Finite

/-! Pass only separated entries to each limit. The error tolerance tends to zero after the two limits for a fixed finite array. -/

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
theorem at_cutoff
    (hp : Tendsto (fun m => p (ψ m)) atTop atTop)
    (hS : X.CutoffLimit c β φ S)
    (r : ∀ v, π (σ v) = v) (st : ∀ x, π (X.θ • x) = o.star (π x))
    {z : SumOf V} (a : ∀ t ∈ z, future t.2) :
    ∀ᶠ m in atTop, Tendsto (finiteGram X c β φ ψ σ z m) atTop
      (𝓝 (rawForm X σ (S (ψ m)) z).re) := by
  have sep : ∀ᶠ m in atTop, ∀ i j : Fin z.length,
      Separate (p (ψ m)) (rawPair X σ (z.get i).2 (z.get j).2) :=
    eventually_all.mpr fun i => eventually_all.mpr fun j =>
      TargetLabelMotion.eventual_separation hp
        (pair_disjoint r st (a _ (z.get_mem i)) (a _ (z.get_mem j)))
  exact sep.mono fun m E => rawForm_limit (Y := fun n => X.value c β (ψ m) (φ n))
    fun i j => hS _ _ (E i j)

theorem finite_iff
    (h : PeriodicLaws o d T) (l : Limits T W')
    (hp : Tendsto (fun m => p (ψ m)) atTop atTop)
    (hS : X.CutoffLimit c β φ S) (hW : PeriodLimit ψ S W)
    (r : ∀ v, π (σ v) = v) (st : ∀ x, π (X.θ • x) = o.star (π x))
    (hl : ∀ w : Word X.R, Disjoined w → W' (w.map fun e => (π e.1,e.2)) = W w)
    {I : Type} {L : List I} {z : I → SumOf V} {B : ℝ} (hb : 0 ≤ B)
    (a : ∀ i ∈ L, ∀ t ∈ z i, future t.2) :
    observed L (fun i => finiteGram X c β φ ψ σ (z i)) (B ^ 2) ↔
      ∀ i ∈ L, osNorm W' (thetaPlus o) (z i) ≤ B := by
  simp only [osNorm, Real.sqrt_le_left hb]
  apply nested (t := fun i m => (rawForm X σ (S (ψ m)) (z i)).re)
  · intro i hi
    rw [← rawForm_os h l r st hl (a i hi)]
    apply rawForm_limit (Y := fun m => S (ψ m))
    exact fun j k => hW _ (pair_disjoint r st
      (a i hi _ ((z i).get_mem j)) (a i hi _ ((z i).get_mem k)))
  · exact fun i hi => at_cutoff hp hS r st (a i hi)

end
end TargetGenerationWords

#print axioms TargetGenerationWords.at_cutoff
#print axioms TargetGenerationWords.finite_iff
