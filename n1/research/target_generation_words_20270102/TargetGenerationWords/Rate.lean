import TargetGenerationWords.Descent

/-! Schedule generation, Theorem 1, as a sufficient input. The index is twice the dimension. Constants and the starting level may depend on the finite test problem. -/

namespace TargetGenerationWords
noncomputable section
open Filter Paper TargetReconstruction
open scoped ComplexConjugate Topology SchwartzMap
variable {V : Type} [AddCommGroup V] [Module ℂ V]
    {W : Word V → ℂ} {M : Submodule ℂ V} {U : Set Space}
    {F G : Context V → ℂ}
def four (W : Word V → ℂ) (θ : Word V → Word V) (M : Submodule ℂ V) (v : V) : Prop :=
  ∀ (f : Test) (U : Set Space), HasCompactSupport f → IsOpen U → IsCompact (closure U) →
    above U → tsupport f ⊆ U →
    ∀ L : List (Word V), (∀ w ∈ L, future w ∧ Beside U w) →
      ∃ (C : ℝ) (scale : ℕ → ℝ), Tendsto scale atTop atTop ∧
        ∀ᶠ q in atTop, ∃ E : SumOf V, (∀ t ∈ E, Inside M U t.2 ∧ t.2.length ≤ 4) ∧
          ∀ w ∈ L, osNorm W θ (error (v,f) E w) ≤ C * scale q ^ (-(4/5 : ℝ))

theorem small {θ : Word V → Word V} {v : V} (a : four W θ M v) : ket W θ M v := by
  intro f D cf op cp ab sub L b ε ep
  obtain ⟨C,r,t,g⟩ := a f D cf op cp ab sub L b
  have z : Tendsto (fun q => C * r q ^ (-(4/5 : ℝ))) atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop (y := (4/5 : ℝ)) (by norm_num)).comp t).const_mul C
  obtain ⟨q,⟨E,i,e⟩,u⟩ := (g.and (z.eventually_le_const ep)).exists
  exact ⟨E,fun a ha => (i a ha).1,fun w hw => (e w hw).trans u⟩

def high (W : Word V → ℂ) (θ : Word V → Word V) (A : ℕ → Set V) : Prop :=
  ∀ k ≥ 10, ∀ v ∈ A k, four W θ (lowerSpan A k) v

variable {o : Ops V} {S : ℕ → Word V → ℂ} {d : ℕ → ℝ} {A : ℕ → Set V}

theorem by_dimension (h : PeriodicLaws o d S) (l : Limits S W)
    {θ : Word V → Word V} (os : OS W θ)
    (base : ∀ k < 10, A k ⊆ M) (estimate : high W θ A) :
    ∀ k, ∀ v ∈ A k, generated W M v :=
  descend (laws h l) base fun k hk v hv => scalar h l os (small (estimate k hk v hv))

theorem by_span (h : PeriodicLaws o d S) (l : Limits S W)
    (base : ∀ k < 10, A k ⊆ M) (estimate : high W (thetaPlus o) A)
    (all : Submodule.span ℂ (⋃ k, A k) = ⊤) : Approximated W M := by
  apply all_letters
  intro v
  refine span (laws h l) (A := ⋃ k, A k) ?_ (by rw [all]; exact Submodule.mem_top)
  intro x hx
  obtain ⟨k,hk⟩ := Set.mem_iUnion.mp hx
  exact by_dimension h l (oriented h l) base estimate k x hk

end
end TargetGenerationWords

#print axioms TargetGenerationWords.four
#print axioms TargetGenerationWords.small
#print axioms TargetGenerationWords.high
#print axioms TargetGenerationWords.by_dimension
#print axioms TargetGenerationWords.by_span
