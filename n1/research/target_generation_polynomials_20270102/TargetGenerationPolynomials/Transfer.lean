import TargetGenerationPolynomials.Matrices

/-! The entire matrix condition descends in either direction along a linear identification preserving each entry. The coefficient list remains fixed when either limit is taken. -/

namespace TargetGenerationPolynomials
noncomputable section
open Paper TargetReconstruction Filter Topology
open TargetGenerationWords TargetGenerationSeeds
open TargetBareTransport (words)
open scoped SchwartzMap ContDiff
variable {V D : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup D] [Module ℂ D]
  {H : SumOf V → ℕ → ℕ → ℝ} {T : SumOf D → ℕ → ℕ → ℝ} {A : ℕ → Set V}
def test (H : SumOf V → ℕ → ℕ → ℝ) (A : ℕ → Set V) : Prop :=
  ∀ k ≥ 10, ∀ v ∈ A k, ∀ (f : Test) (U : Set Space), HasCompactSupport f →
    IsOpen U → IsCompact (closure U) → above U → tsupport f ⊆ U →
    ∀ L : List (Word V), (∀ w ∈ L, usable A U w) →
      ∃ (C : ℝ) (r : ℕ → ℝ), 0 ≤ C ∧ Tendsto r atTop atTop ∧
        ∀ᶠ q in atTop, ∃ E : SumOf V, (∀ t ∈ E, Inside (lowerSpan A k) U t.2 ∧
          t.2.length ≤ 4) ∧ observed L
            (fun w => H (error (v,f) E w))
            ((C * r q ^ (-(4/5 : ℝ))) ^ 2)

theorem transport (f : V →ₗ[ℂ] D) (e : ∀ z, H z = T (push f z)) :
    test H A ↔ test T (image f A) := by
  constructor
  · rintro g k hk _ ⟨x,hx,rfl⟩ t U cf op cp ab sub L u
    obtain ⟨R,rfl,uR⟩ := lift_list u
    obtain ⟨C,s,cn,a,b⟩ := g k hk x hx t U cf op cp ab sub R uR
    refine ⟨C,s,cn,a,?_⟩
    filter_upwards [b] with q gq
    obtain ⟨E,i,y⟩ := gq
    refine ⟨push f E,send_inside_sum f i,?_⟩
    simp only [observed,List.forall_mem_map] at y ⊢
    simpa only [e,push_error] using y
  · intro g k hk x hx t U cf op cp ab sub L u
    have mv : ∀ w ∈ L.map (words f), usable (image f A) U w := by
      intro w hw
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hw
      exact send_usable f (u v hv)
    obtain ⟨C,s,cn,a,b⟩ := g k hk (f x) ⟨x,hx,rfl⟩ t U cf op cp ab sub _ mv
    refine ⟨C,s,cn,a,?_⟩
    filter_upwards [b] with q gq
    obtain ⟨E,i,y⟩ := gq
    obtain ⟨R,rfl,eR⟩ := lift_inside_sum i
    refine ⟨R,eR,?_⟩
    simpa only [observed,List.forall_mem_map,e,push_error] using y

end
end TargetGenerationPolynomials

#print axioms TargetGenerationPolynomials.test
#print axioms TargetGenerationPolynomials.transport
