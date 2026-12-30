import XuGap.FilledSource

/-!
# A sufficient criterion with no prior all-group or propagated bounds
-/

noncomputable section
namespace XuGap.Filled

variable {Λ : Type} [DecidableEq Λ] {S : Scale} {O : Onset S} {G C : ℝ}

structure Sources (Z : Geometry S G) (O : Onset S)
    (Y : ℕ → Sheet Λ) (N : ℕ) (C : ℝ) : Prop where
  hC : 0 ≤ C
  individual : ∀ l ≤ N, ∀ z, ∀ s : Finset (Y l).index,
    (↑s : Set (Y l).index) ⊆ (Y l).localSet z → oneSet Z l C s (Y l).x
  start : ∀ z, (Y N).crossSet z = ∅
  walk : ∀ l < N, O.start ≤ l → ∀ z, ∀ i ∈ (Y l).crossSet z,
    ∃ m : ℕ, 2 ≤ m ∧ Nonempty (↥((Y l).x i).labels ↪ Fin m × Fin Z.p) ∧
      Nonempty (Walk S l m ((Y l).x i).cover)
  rule : ∀ l < N, ∀ r : ℝ, 0 < r → r ≤ 1 → generated (Y l) S l (Y (l+1)) r

theorem Sources.inputs {Z : Geometry S G} {Y : ℕ → Sheet Λ} {N : ℕ}
    (h : Sources Z O Y N C) : Inputs S O Y N G C := by
  refine ⟨(boxBudget_nonneg _ _ _).trans Z.hG, h.hC, ?_, h.start, ?_, ?_⟩
  · exact fun l hl z s hs => oneSet.chart Z (h.individual l hl z s hs) h.hC
  · intro l hl ho z i hi
    obtain ⟨m, hm, ⟨e⟩, ⟨w⟩⟩ := h.walk l hl ho z i hi
    exact ⟨m,hm,Z.degree e,w.cover hm⟩
  · exact fun l hl r hr hu => (h.rule l hl r hr hu).raw hr.le

#print axioms XuGap.Filled.Sources
#print axioms XuGap.Filled.Sources.inputs

end XuGap.Filled
