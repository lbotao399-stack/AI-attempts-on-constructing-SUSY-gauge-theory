import XuGap.OriginalU05OSGramLimit851
open Set Filter Topology
namespace XuGap.NativeSchwartz
theorem originalU05ActualIteratedSelection851 {I : Type*} [Countable I]
    (W : ℕ → ℕ → I → ℂ) (K : ℕ) (B : ℕ → ℕ → I → ℝ)
    (hB : ∀ d n l i, ‖W d (n+l*K) i‖ ≤ B d l i)
    (P : ℕ → ℕ) (hP : StrictMono P)
    (C : I → ℝ)
    (hC : ∀ (s : ℕ → ℕ) (V : ℕ → ℕ → I → ℂ), StrictMono s →
      (∀ d l i, Tendsto (fun n => W d (s n+l*K) i) atTop (𝓝 (V d l i))) →
      ∀ d i, ‖V (P d) 0 i‖ ≤ C i) :
    ∃ (s p : ℕ → ℕ) (V : ℕ → ℕ → I → ℂ) (v : I → ℂ),
      StrictMono s ∧ StrictMono p ∧
      (∀ d l i, Tendsto (fun n => W d (s n+l*K) i) atTop (𝓝 (V d l i))) ∧
      (∀ i, Tendsto (fun n => V (P (p n)) 0 i) atTop (𝓝 (v i))) ∧
      (∀ i, ‖v i‖ ≤ C i) ∧ StrictMono (P ∘ p) := by
  obtain ⟨s,V,hs,hV⟩ := originalU05SameShiftedCutoff851 W K B hB
  obtain ⟨p,v,hp,hv,ht⟩ := originalU05CommonCountableSubsequence851
      (fun d i => V (P d) 0 i) C (hC s V hs hV)
  exact ⟨s,p,V,v,hs,hp,hV,ht,hv,hP.comp hp⟩
#print axioms originalU05ActualIteratedSelection851
end XuGap.NativeSchwartz
