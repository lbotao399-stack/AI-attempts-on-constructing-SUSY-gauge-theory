import OsSlabClaim

/-!
# The closure of the graph is single-valued
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate NNReal
open GoT
namespace OsReflection
variable {W : Type}

theorem closing (S : Space W) :
    letI := S.normed
    letI := S.inner
    ∀ (O B : Module.End ℂ (LinearMap.range S.read)) (c : ℂ),
      (∀ x y : LinearMap.range S.read, ⟪(y : S.H),(O x : S.H)⟫_ℂ =
        ⟪c • (B y : S.H),(x : S.H)⟫_ℂ) → Closing S O := by
  letI := S.normed
  letI := S.inner
  intro O B c h z hz
  have e (y : LinearMap.range S.read) : ⟪(y : S.H),z⟫_ℂ = 0 := by
    let w := c • (B y : S.H)
    let K := {p : S.H × S.H | ⟪(y : S.H),p.2⟫_ℂ = ⟪w,p.1⟫_ℂ}
    have k : IsClosed K := isClosed_eq (by fun_prop) (by fun_prop)
    have i : ((0,z) : S.H × S.H) ∈ K := by
      refine closure_minimal ?_ k hz
      rintro _ ⟨v,rfl⟩
      exact h v y
    exact (show ⟪(y : S.H),z⟫_ℂ = ⟪w,(0 : S.H)⟫_ℂ from i).trans (inner_zero_right _)
  apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  exact S.dense.induction_on (p := fun v => ⟪v,z⟫_ℂ = 0) z
    (isClosed_eq (by fun_prop) continuous_const) (fun u => e (S.read.rangeRestrict u))

#print axioms OsReflection.closing
end OsReflection
