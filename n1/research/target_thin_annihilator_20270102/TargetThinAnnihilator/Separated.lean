import TargetThinAnnihilator.Uniform
import TargetThinAnnihilator.PhysicalTransfer

/-! One onset for all fields, lists and stencils obeying the same growth estimates. The centered estimates are required only through the stated degree. -/

namespace TargetThinAnnihilator
noncomputable section
open Paper TargetThinNull TargetThinVolume
theorem separated {D a δ ε : ℝ} (hδ : 0 < δ) (he : 0 < ε) :
    ∃ X : ℝ, ∀ z ≥ X, ∀ {N : ℕ+} {β : ℝ} {c : SU2 → ℝ}
      {α : Type*} (t : α → ℕ) (x : α → Lattice N)
      (F : α → Observable N) (w : List α) (L R : Observable N)
      {ι : Type*} (s : Finset ι) (p : ι → List (Component N)) (b : ι → ℝ)
      {r m q : ℕ} {B : ℝ}, IsCutoff c → 0 < r → δ * z ≤ r →
      w.Pairwise (clearance t x r) → clearWord t x F w L R β c →
      (∀ i ∈ w, Tame (F i)) → Tame L → Tame R →
      represents s p b β c (originalProduct F w L R) → (∀ i ∈ s, 0 ≤ b i) →
      (∀ i ∈ s, (p i).length ≤ q) → 0 ≤ B → (marked t x w).card ≤ m →
      (∀ P : List (Component N), P.length ≤ q + m →
        centeredPrice β c P ≤ B * ‖vacuum N β c‖) →
      (1 + (∑ i ∈ s, b i) * (2^(q/2)*B)) * (m:ℝ)^2 ≤ D * z ^ a →
      ‖expectation β c (reducedProduct t x F w L R) -
        expectation β c (originalProduct F w L R)‖ < ε := by
  obtain ⟨X,hX⟩ := beyond (D := D) (a := a) hδ he
  refine ⟨X,?_⟩
  intro z hz N β c α t x F w L R ι s p b r m q B hc hr hδr hw hs hF hL hR h hb hq hB hm hv hcost
  have hn : 0 ≤ ∑ i ∈ s, b i := Finset.sum_nonneg hb
  obtain ⟨small,goal⟩ := hX z hz m r ((∑ i ∈ s, b i) * (2^(q/2)*B)) (by positivity) hδr hcost
  exact lt_of_le_of_lt
    (physical_transfer t x F w L R s p b hc hr hw hs hF hL hR h hb hq hB hm hv small) goal

end
end TargetThinAnnihilator

#print axioms TargetThinAnnihilator.separated
