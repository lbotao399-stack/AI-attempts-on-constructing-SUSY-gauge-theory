import EvenVariation
import Components

/-!
# Both supercurrents obey graded locality against every label
-/
noncomputable section
open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix
open GoT GoT.Theory
namespace LocalStress
variable {T : Theory}

theorem graded_left (s : Seed T) {f h : Test} (sep : Spacelike f h)
    (V : T.L) (α : Fin 2) : ∀ μ, bracket T f h V (T.J μ α) = 0 := by
  apply components
  intro a b
  have h₁ := local_variation s sep V _ (even_bi s a b) (T.Q α) (T.δ α)
    (fun U g => (s.variation α U g).1)
  have h₂ := local_variation s sep V T.φb (s.φ_scalar _).2 (T.Qb b) (T.δb b)
    (fun U g => (s.variation b U g).2)
  rw [s.δR, map_sub, map_smul, Theory.lamb, h₂, smul_zero, sub_zero] at h₁
  simpa only [Theory.bi,map_sum,map_smul] using h₁

theorem graded_right (s : Seed T) {f h : Test} (sep : Spacelike f h)
    (V : T.L) (α : Fin 2) : ∀ μ, bracket T f h V (T.Jb μ α) = 0 := by
  apply components
  intro a b
  have h₁ := local_variation s sep V _ (even_bi s a b) (T.Qb α) (T.δb α)
    (fun U g => (s.variation α U g).2)
  have h₂ := local_variation s sep V T.φ (s.φ_scalar _).1 (T.Q a) (T.δ a)
    (fun U g => (s.variation a U g).1)
  rw [s.δbR, map_add, map_smul, Theory.lam, h₂, smul_zero, add_zero, map_neg,
    neg_eq_zero] at h₁
  simpa only [Theory.bi,map_sum,map_smul] using h₁

#print axioms LocalStress.graded_left
#print axioms LocalStress.graded_right
end LocalStress
