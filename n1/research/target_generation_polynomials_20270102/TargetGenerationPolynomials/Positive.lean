import TargetGenerationPolynomials.OneSum

/-! The signed finite contributions have nonnegative iterated limits on the selected physical sequence. The intermediate vacuum and the cutoff matrices need no sign assumption. -/

namespace TargetGenerationPolynomials
noncomputable section
open Matrix Paper TargetReconstruction Filter Topology
open TargetProductBridge
open TargetGenerationWords TargetGenerationSeeds
open TargetBareDifferences (Seeds code family family_path D action familyDiff move_lift choose_pair Readings)
open scoped SchwartzMap ContDiff
variable {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+} {Z : ℕ → ℕ → Matrix Field Field ℂ}
  {X : RawArray p N Z} {ι : Bare →ₗ[ℂ] X.R} {mix : ℕ → ℕ → Bare →ₗ[ℂ] Bare}
  {ref : (Field → ℂ) →ₗ[ℂ] Bare} {c : SU2 → ℝ} {β : ℕ → ℕ → ℝ}
  {V : Type} [AddCommGroup V] [Module ℂ V] {π : X.R →ₗ[ℂ] V}
variable {φ ψ : ℕ → ℕ} {S : ℕ → Word X.R → ℂ} {W : Word X.R → ℂ} {W' : Word V → ℂ}
variable {F : Seeds} {A : ℕ → Set V} {M : Submodule ℂ V} {L : Bare →ₗ[ℂ] V}
  {s : V →ₗ[ℂ] TargetBareDifferences.Pair} {D' : Fin 4 → V →ₗ[ℂ] V}
open TargetBareClover (reference project maps project_range project_idem)
open TargetLabelMotion (Index reduce remainder)

open TargetBareTransport (words)
open TargetBareClover (mixtures)
open TargetReconstruction.Periodic TargetReconstruction.Periodic.Energy
open TargetReconstruction.Periodic.WordN
open scoped ComplexConjugate
variable {G : ℕ → Set Bare} {o : Ops V} {d : ℕ → ℝ} {T : ℕ → Word V → ℂ}
theorem finite_limit (per : PeriodicLaws o d T) (lim : Limits T W')
    (hp : Tendsto (fun m => p (ψ m)) atTop atTop)
    (hS : X.CutoffLimit c β φ S) (hW : PeriodLimit ψ S W)
    (st : ∀ x, π (X.θ • x) = o.star (π x))
    (hl : ∀ w : Word X.R, Disjoined w → W' (words π w) = W w)
    (z : SumOf X.R) (a : ∀ t ∈ z, future t.2) :
    ∃ v, converges (finiteGram X c β φ ψ id z) v ∧ 0 ≤ v := by
  let w := push π z
  have fw : ∀ t ∈ w, future t.2 := by
    simpa only [w,push,List.forall_mem_map,same_future] using a
  refine ⟨(rawForm X id W z).re,⟨fun m => (rawForm X id (S (ψ m)) z).re,
    ?_,at_raw hp hS st a⟩,?_⟩
  · apply rawForm_limit (Y := fun m => S (ψ m))
    exact fun j k => hW _ (separated st
      (a _ (z.get_mem j)) (a _ (z.get_mem k)))
  · rw [project_form per lim st hl a]
    exact ((oriented per lim).2.2 w.length (fun i => (w.get i).2)
      (fun i => fw _ (w.get_mem i)) (fun i => (w.get i).1)).1

end
end TargetGenerationPolynomials

#print axioms TargetGenerationPolynomials.finite_limit
