import ToVIInput
import OsQuotient

/-! A scalar test of the error in the OS form transports density to any family
of admissible words, including separated representatives of contact classes. -/
noncomputable section
open Set
open scoped InnerProductSpace
open OsReflection
namespace OSInsertion
variable {W H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {K : W → W → ℂ}

theorem covers_all {G : Set W} (all : ∀ b, b ∈ G) : Covers K G := by
  intro b ε e
  refine ⟨atom b,Submodule.subset_span ⟨b,all b,rfl⟩,?_⟩
  simp only [sub_self,form,Finsupp.sum_zero_index,Complex.zero_re]
  exact sq_pos_of_pos e

theorem reduce (q : (W →₀ ℂ) →ₗ[ℂ] H) (d : DenseRange q)
    (k : ∀ c, ⟪q c,q c⟫_ℂ = form K c c) {G : Set W} (cover : Covers K G) :
    Dense (Submodule.span ℂ (range (fun w : G => q (atom w.val))) : Set H) := by
  let M := Submodule.span ℂ (range (fun w : G => q (atom w.val)))
  have sub : Submodule.span ℂ (atom '' G) ≤ M.comap q := by
    apply Submodule.span_le.mpr
    rintro _ ⟨w,hw,rfl⟩
    exact Submodule.subset_span ⟨⟨w,hw⟩,rfl⟩
  have gen (w : W) : q (atom w) ∈ M.topologicalClosure := by
    refine Metric.mem_closure_iff.mpr fun ε e => ?_
    obtain ⟨c,hc,a⟩ := cover w ε e
    refine ⟨q c,sub hc,?_⟩
    rw [dist_eq_norm,← map_sub]
    rw [← k] at a
    change RCLike.re ⟪q (atom w - c),q (atom w - c)⟫_ℂ < ε^2 at a
    rw [inner_self_eq_norm_sq] at a
    exact lt_of_pow_lt_pow_left₀ 2 e.le a
  have inc : Submodule.span ℂ (range (fun w => q (atom w))) ≤ M.topologicalClosure := by
    apply Submodule.span_le.mpr
    rintro _ ⟨w,rfl⟩
    exact gen w
  exact fun y => closure_minimal inc M.isClosed_topologicalClosure (OsReflection.total q d y)

theorem dense_atoms (S : Space W) :
    letI := S.normed
    letI := S.inner
    ∀ J : S.H ≃ₗᵢ[ℂ] H, Dense (Submodule.span ℂ (range (fun w => J (vector S w))) : Set H) := by
  letI := S.normed
  letI := S.inner
  intro J
  exact OsReflection.total (J.toLinearEquiv.toLinearMap.comp S.read)
    (J.surjective.denseRange.comp S.dense J.continuous)

#print axioms OSInsertion.covers_all
#print axioms OSInsertion.reduce
#print axioms OSInsertion.dense_atoms
end OSInsertion
