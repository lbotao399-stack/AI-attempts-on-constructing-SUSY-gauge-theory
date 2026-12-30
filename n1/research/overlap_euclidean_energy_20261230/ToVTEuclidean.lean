import ToVTFamily

/-! Uniformly translated real probability profiles give the required sequence
of OS words. Their scalar matrix entries use the original kernel. -/
noncomputable section
open Set Filter Topology MeasureTheory
open GoT GoT.Theory
namespace OSInsertion
variable {W : Type} {n : ℕ}

theorem profiles_of_tests {K : W → W → ℂ} {b : W} {g : (Fin n → E4) → ℂ}
    {U : (Fin n → Test) → W} {C : Set (Fin n → E4)} {F : W → (Fin n → E4) → ℂ}
    {Z : ((Fin n → E4) × (Fin n → E4)) → ℂ} (a : EuclideanTests K b g U C F Z) :
    ∃ (u : (Fin n → E4) → ℕ → W) (p : (Fin n → E4) → ℕ → (Fin n → E4) → ℝ),
      Profiles K b g u C p F Z := by
  have k : IsCompact (tsupport g) :=
    a.compact.of_isClosed_subset (isClosed_tsupport _) (a.inside.trans interior_subset)
  obtain ⟨f,_,c,r⟩ := family k a.inside
  let h := fun x j i => f x i j
  refine ⟨fun x j => U (h x j),fun x j => tensor (h x j),
    a.compact,a.weight,?_,c,?_,a.entry,a.pair,a.original,?_,?_⟩
  · exact (subset_tsupport g).trans (a.inside.trans interior_subset)
  · exact fun x hx => (r x (subset_tsupport _ hx)).2
  · exact fun w x hx j => a.one w _ ((r x (subset_tsupport _ hx)).1 j)
  intro x hx jk
  have e := (r x (subset_tsupport _ hx)).1
  exact a.two _ _ (e jk.1) (e jk.2)

#print axioms OSInsertion.profiles_of_tests
end OSInsertion
