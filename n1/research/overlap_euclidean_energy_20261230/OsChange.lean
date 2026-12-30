import OsCorrectionClaim
import OsSpace

/-!
# A change of both half-words preserves positivity and the original Gram entries
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate NNReal
open GoT
namespace OsReflection
variable {W Z H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem gram_positive (f : W → H) : Positive (fun u v => ⟪f u,f v⟫_ℂ) := by
  intro ι k u c
  let x := ∑ i, c i • f (u i)
  have e : ⟪x,x⟫_ℂ = quadratic (fun i j => ⟪f (u i),f (u j)⟫_ℂ) c := by
    unfold x quadratic
    rw [sum_inner]
    simp only [inner_sum,inner_smul_left,inner_smul_right]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    exact mul_left_comm _ _ _
  rw [← e,inner_self_eq_norm_sq_to_K]
  change ((‖x‖ : ℂ)^2).im = 0 ∧ 0 ≤ ((‖x‖ : ℂ)^2).re
  rw [← Complex.ofReal_pow,Complex.ofReal_im,Complex.ofReal_re]
  exact ⟨rfl,sq_nonneg _⟩

theorem change_words : ChangeClaim := by
  intro W Z K J a p h
  constructor
  · obtain ⟨S,b⟩ := realize p
    letI := S.normed
    letI := S.inner
    have e : J = fun z w => ⟪S.read (a z),S.read (a w)⟫_ℂ :=
      funext fun z => funext fun w => (h z w).trans (b.1 _ _).symm
    rw [e]
    intro ι i u
    exact gram_positive (fun z => S.read (a z)) u
  · intro S b
    letI := S.normed
    letI := S.inner
    refine ⟨fun z w => (b.1 _ _).trans (h z w).symm,?_⟩
    intro e
    apply b.2.2.2.2.mono
    apply Submodule.span_mono
    rintro _ ⟨w,rfl⟩
    obtain ⟨z,k⟩ := e w
    exact ⟨z,congrArg S.read k⟩

#print axioms OsReflection.gram_positive
#print axioms OsReflection.change_words
end OsReflection
