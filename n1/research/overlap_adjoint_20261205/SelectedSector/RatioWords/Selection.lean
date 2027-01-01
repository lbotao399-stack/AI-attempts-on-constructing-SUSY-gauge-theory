import RatioWords.Paths

/-! An arbitrary finite injection fits into a finite sum of full word layers. The cutoff depends on the selection and drops out of the final estimates. -/
namespace XuGap.RatioWords
noncomputable section
open scoped BigOperators

open Step17Source.Occupied.Marked
open Matrix ActualPhysicalWindowResidual851 ActualRatioEndpointEnvelope851
open WindowJets (Bounds Geometry decay)
variable {G I Γ : Type} {A E : Matrix G G ℝ} {d : G → G → ℝ}
  {σ P Q e a t L H K : ℝ}
variable [Fintype I] [Fintype G] [Fintype Γ]

theorem selected (lab : Γ ↪ RatioLabel G I) (p : RatioLabel G I → ℝ) (hp : ∀ q, 0 ≤ p q) :
    ∃ N : ℕ, (∑ γ, p (lab γ)) ≤ (∑ i, p (.linear i)) +
      ∑ n ∈ Finset.range N, ∑ i, ∑ j, ∑ x : G, ∑ f : Fin n → G,
        p (.quadratic i j x (List.ofFn f)) := by
  classical
  let len : RatioLabel G I → ℕ
    | .linear _ => 0
    | .quadratic _ _ _ l => l.length
  let N := Finset.univ.sup (fun γ => len (lab γ)) + 1
  let Z := I ⊕ (Σ n : Fin N, I × I × G × (Fin n.val → G))
  let read : Z → RatioLabel G I
    | .inl i => .linear i
    | .inr ⟨_,i,j,x,f⟩ => .quadratic i j x (List.ofFn f)
  have cover (γ : Γ) : ∃ z, read z = lab γ := by
    have h : len (lab γ) < N :=
      Nat.lt_succ_of_le (Finset.le_sup (f := fun γ => len (lab γ)) (Finset.mem_univ γ))
    cases he : lab γ with
    | linear i => exact ⟨.inl i,rfl⟩
    | quadratic i j x l =>
      rw [he] at h
      exact ⟨.inr ⟨⟨l.length,h⟩,i,j,x,l.get⟩,by simp [read]⟩
  choose lift hl using cover
  have inj : Function.Injective lift := by
    intro u v huv
    exact lab.injective ((hl u).symm.trans ((congrArg read huv).trans (hl v)))
  have s := WindowJets.restrict_sum (⟨lift,inj⟩ : Γ ↪ Z) (fun z => p (read z))
    (fun _ => hp _)
  simp only [Function.Embedding.coeFn_mk,hl,Z,Fintype.sum_sum_type,Fintype.sum_sigma,
    Fintype.sum_prod_type,read] at s
  refine ⟨N,?_⟩
  rw [← Fin.sum_univ_eq_sum_range]
  exact s

end
end XuGap.RatioWords
#print axioms XuGap.RatioWords.selected
