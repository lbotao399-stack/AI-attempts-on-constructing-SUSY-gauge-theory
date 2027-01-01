import TargetGenerationPolynomials.Bounds

/-! Use a single scalar estimate for the common error combination and all the words on a specified list. The normalization can depend on that list. -/

namespace TargetGenerationPolynomials
noncomputable section
open Paper TargetReconstruction Filter Topology
open TargetGenerationWords TargetGenerationSeeds
open TargetBareTransport (words)
open scoped SchwartzMap ContDiff
variable {V D : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup D] [Module ℂ D]
  {H : SumOf V → ℕ → ℕ → ℝ} {T : SumOf D → ℕ → ℕ → ℝ} {A : ℕ → Set V}
def sumTest (H : SumOf V → ℕ → ℕ → ℝ) (A : ℕ → Set V) : Prop :=
  ∀ k ≥ 10, ∀ v ∈ A k, ∀ (f : Test) (U : Set Space), HasCompactSupport f →
    IsOpen U → IsCompact (closure U) → above U → tsupport f ⊆ U →
    ∀ L : List (Word V), (∀ w ∈ L, usable A U w) →
      ∃ (C : ℝ) (r : ℕ → ℝ), 0 ≤ C ∧ Tendsto r atTop atTop ∧
        ∀ᶠ q in atTop, ∃ E : SumOf V, (∀ t ∈ E, Inside (lowerSpan A k) U t.2 ∧
          t.2.length ≤ 4) ∧ small (total L
            (fun w => H (error (v,f) E w)))
            ((C * r q ^ (-(4/5 : ℝ))) ^ 2)

theorem one_sum (h : ∀ z, (∀ t ∈ z, future t.2) →
    ∃ v, converges (H z) v ∧ 0 ≤ v) : test H A ↔ sumTest H A := by
  constructor
  · intro g k hk x hx f U cf op cp ab sub L u
    obtain ⟨C,s,cn,t,a⟩ := g k hk x hx f U cf op cp ab sub L u
    refine ⟨√(L.length : ℝ) * C,s,by positivity,t,?_⟩
    filter_upwards [a] with q gq
    obtain ⟨E,e,b⟩ := gq
    exact ⟨E,e,total_small (fun i hi => h _ (error_future ab cf sub e (u i hi))) _ _ b⟩
  · intro g k hk x hx f U cf op cp ab sub L u
    obtain ⟨C,s,cn,t,a⟩ := g k hk x hx f U cf op cp ab sub L u
    refine ⟨C,s,cn,t,?_⟩
    filter_upwards [a] with q gq
    obtain ⟨E,e,b⟩ := gq
    exact ⟨E,e,all_small (fun i hi => h _ (error_future ab cf sub e (u i hi))) b⟩

end
end TargetGenerationPolynomials

#print axioms TargetGenerationPolynomials.sumTest
#print axioms TargetGenerationPolynomials.one_sum
