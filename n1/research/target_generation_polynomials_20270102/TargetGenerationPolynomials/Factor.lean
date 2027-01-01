import TargetGenerationPolynomials.Constant

/-! The complete estimate only reads the images of the generating families under a map whose kernel is invisible in separated slots. Lifting the exterior words does not need a linear or equivariant choice of representatives. -/

namespace TargetGenerationPolynomials
noncomputable section
open Paper TargetReconstruction Filter Topology
open TargetGenerationWords TargetGenerationSeeds
open TargetBareTransport (words)
open TargetReconstruction.Periodic TargetReconstruction.Periodic.Energy
open TargetReconstruction.Periodic.WordN
open scoped ComplexConjugate SchwartzMap ContDiff
variable {V : Type} [AddCommGroup V] [Module ℂ V] {W : Word V → ℂ}
  {o : Ops V} {d : ℕ → ℝ} {T : ℕ → Word V → ℂ} {u v : Word V}
  {A : ℕ → Set V}
theorem factor {D : Type} [AddCommGroup D] [Module ℂ D]
    (per : PeriodicLaws o d T) (lim : Limits T W) (a : Words.SmearedLaws W)
    (P : V →ₗ[ℂ] D) (ker : LinearMap.ker P ≤ invisible a)
    {B : ℕ → Set V} (e : image P A = image P B) :
    original W (thetaPlus o) A ↔ original W (thetaPlus o) B := by
  let σ := Function.invFun P
  have h : ∀ x, σ (P x) - x ∈ invisible a := by
    intro x
    apply ker
    rw [LinearMap.mem_ker,map_sub,sub_eq_zero]
    exact Function.invFun_eq (show P x ∈ Set.range P from ⟨x,rfl⟩)
  have r : ∀ z, value W (thetaPlus o) z =
      (fun y => value W (thetaPlus o) (push σ y)) (push P z) := by
    intro z
    rw [push_value per lim a h]
    simp only [push,words,List.map_map,Function.comp_def]
  have equiv := fun (G : ℕ → Set V) => transport (A := G)
    (T := fun y => value W (thetaPlus o) (push σ y)) P r
  rw [← test_iff,← test_iff,equiv A,equiv B,e]

theorem invisible_iff (per : PeriodicLaws o d T) (lim : Limits T W)
    (a : Words.SmearedLaws W) {B : ℕ → Set V}
    (e : image (invisible a).mkQ A = image (invisible a).mkQ B) :
    original W (thetaPlus o) A ↔ original W (thetaPlus o) B :=
  factor per lim a _ (le_of_eq (Submodule.ker_mkQ _)) e

end
end TargetGenerationPolynomials

#print axioms TargetGenerationPolynomials.factor
#print axioms TargetGenerationPolynomials.invisible_iff
