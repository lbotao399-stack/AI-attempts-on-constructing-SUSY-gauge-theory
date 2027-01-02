import TargetThinQuotient.Schedule

/-! Free representatives may change by any combination of equation and derivative columns before passing to the thin profile. -/

namespace TargetThinQuotient
noncomputable section
open Filter Topology
variable {I B E : Type} [Fintype I] [NormedAddCommGroup B] [NormedSpace ℂ B]
    [SeminormedAddCommGroup E] [NormedSpace ℂ E] {v : I → B} {K δ κ : ℝ}
variable {J I₁ I₂ : Type} [Fintype J] {a : I₁ → B} {n : I₂ → B}
theorem adjusted (u : I₁ → B)
    (e : Submodule.span ℂ (Set.range a) ⊔ Submodule.span ℂ (Set.range n) = ⊤)
    (r : ∀ i, u i - a i ∈ Submodule.span ℂ (Set.range n)) :
    Submodule.span ℂ (Set.range (Sum.elim u n)) = ⊤ := by
  let M := Submodule.span ℂ (Set.range (Sum.elim u n))
  have b : Submodule.span ℂ (Set.range n) ≤ M := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact Submodule.subset_span ⟨Sum.inr i,rfl⟩
  have c : Submodule.span ℂ (Set.range a) ≤ M := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    have g : u i ∈ M := Submodule.subset_span ⟨Sum.inl i,rfl⟩
    change a i ∈ M
    simpa only [sub_sub_cancel] using M.sub_mem g (b (r i))
  exact top_unique (e ▸ sup_le c b)

end
end TargetThinQuotient

#print axioms TargetThinQuotient.adjusted
