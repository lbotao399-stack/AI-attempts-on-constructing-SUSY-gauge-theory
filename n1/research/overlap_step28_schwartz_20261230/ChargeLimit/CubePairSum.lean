import ChargeLimit.CubeLabels

/-! Account for the factor two in a contraction with both orientations. -/
noncomputable section
open Paper Matrix
namespace ChargeLimit.Cube
variable {i j r s μ : Fin 4} {c : Bool}
variable {E : Type} [AddCommMonoid E]

lemma increasing (F : Fin 4 → Fin 4 → E) :
    (∑ r, ∑ s, if r < s then F r s else 0) = ∑ p : Pair, F p.val.1 p.val.2 := by
  let f : Fin 4 × Fin 4 → E := fun p => F p.1 p.2
  have h := Finset.sum_subtype (F:=(inferInstance : Fintype Pair))
    (p:=fun p : Fin 4 × Fin 4 => p.1 < p.2)
    (Finset.univ.filter fun p => p.1 < p.2) (by simp) f
  rw [Finset.sum_filter,Fintype.sum_prod_type] at h
  exact h

theorem sum_pairs (F : Fin 4 → Fin 4 → E) (h0 : ∀ r, F r r = 0)
    (hs : ∀ r s, F s r = F r s) :
    (∑ r, ∑ s, F r s) = ∑ p : Pair, 2 • F p.val.1 p.val.2 := by
  have h (r s : Fin 4) : F r s =
      (if r < s then F r s else 0) + (if s < r then F s r else 0) := by
    rcases lt_trichotomy r s with h|rfl|h
    · simp [h,h.not_gt]
    · simp [h0]
    simp [h,h.not_gt,hs r s]
  have he := Finset.sum_congr (s₁:=Finset.univ) rfl fun r _ =>
    Finset.sum_congr (s₁:=Finset.univ) rfl fun s _ => h r s
  rw [he]
  simp only [Finset.sum_add_distrib,two_smul]
  rw [Finset.sum_comm (f:=fun r s => if s < r then F s r else 0),increasing]

end ChargeLimit.Cube
