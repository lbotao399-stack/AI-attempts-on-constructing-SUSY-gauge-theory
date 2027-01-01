import TargetGenerationSeeds.Interior

/-! Project the raw, unpermuted matrix in the indicated order. Time reversal is applied in the raw array. No lift of the projected reflection is chosen. -/

namespace TargetGenerationSeeds
noncomputable section
open Matrix Paper TargetReconstruction Filter Topology
open TargetProductBridge
open TargetGenerationWords TargetBareDifferences
open scoped SchwartzMap ContDiff
variable {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+} {Z : ℕ → ℕ → Matrix Field Field ℂ}
  {X : RawArray p N Z} {ι : Bare →ₗ[ℂ] X.R} {mix : ℕ → ℕ → Bare →ₗ[ℂ] Bare}
  {ref : (Field → ℂ) →ₗ[ℂ] Bare} {c : SU2 → ℝ} {β : ℕ → ℕ → ℝ}
  {V : Type} [AddCommGroup V] [Module ℂ V] {π : X.R →ₗ[ℂ] V}
variable {φ ψ : ℕ → ℕ} {S : ℕ → Word X.R → ℂ} {W : Word X.R → ℂ} {W' : Word V → ℂ}
open TargetBareTransport (words)
open TargetReconstruction.Periodic TargetReconstruction.Periodic.Energy
open TargetReconstruction.Periodic.WordN
open scoped ComplexConjugate
variable {o : Ops V} {d : ℕ → ℝ} {T : ℕ → Word V → ℂ}
theorem reflected (st : ∀ x, π (X.θ • x) = o.star (π x)) (u v : Word X.R) :
    words π (rawPair X id u v) = words π v ++ rf o (words π u) := by
  simp [words,rawPair,List.map_reverse,rf,Function.comp_def,st]

theorem separated (st : ∀ x, π (X.θ • x) = o.star (π x))
    {u v : Word X.R} (a : future u) (b : future v) :
    Disjoined (rawPair X id u v) := by
  rw [← TargetBareTransport.disjoined π,reflected st]
  exact join ((same_future π).mpr b) (to_past _ ((same_future π).mpr a))

theorem entry (h : PeriodicLaws o d T) (l : Limits T W')
    (st : ∀ x, π (X.θ • x) = o.star (π x))
    (hl : ∀ w : Word X.R, Disjoined w → W' (words π w) = W w)
    {u v : Word X.R} (a : future u) (b : future v) :
    W (rawPair X id u v) = W' (thetaPlus o (words π u) ++ words π v) := by
  rw [← hl _ (separated st a b), reflected st,
    future_entry h l ((same_future π).mpr a) ((same_future π).mpr b)]

theorem project_form (h : PeriodicLaws o d T) (l : Limits T W')
    (st : ∀ x, π (X.θ • x) = o.star (π x))
    (hl : ∀ w : Word X.R, Disjoined w → W' (words π w) = W w)
    {z : SumOf X.R} (a : ∀ t ∈ z, future t.2) :
    rawForm X id W z = TargetGenerationWords.form W' (thetaPlus o) (fun i => ((push π z).get i).2)
      (fun i => ((push π z).get i).1) := by
  have len : z.length = (push π z).length := by simp [push]
  unfold rawForm TargetGenerationWords.form
  refine Fintype.sum_equiv (finCongr len) _ _ fun i => ?_
  refine Fintype.sum_equiv (finCongr len) _ _ fun j => ?_
  rw [entry h l st hl (a _ (z.get_mem i)) (a _ (z.get_mem j))]
  simp only [push,List.get_eq_getElem,List.getElem_map]
  rfl

end
end TargetGenerationSeeds

#print axioms TargetGenerationSeeds.reflected
#print axioms TargetGenerationSeeds.separated
#print axioms TargetGenerationSeeds.entry
#print axioms TargetGenerationSeeds.project_form
