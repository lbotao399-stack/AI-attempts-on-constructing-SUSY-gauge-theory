import XuGap.ContactTriangular

/-!
# Invertibility at every truncation of the source hierarchy

Keeping the identical physical list and changing auxiliary rows
changes a coefficient only by terms of smaller degree. In particular
the two lists of all coefficients have exactly the same filtered span.
-/

noncomputable section
open Matrix
namespace XuGap

variable {r : ActualU1FiniteRegulator} (M : Submodule ℂ (r.gaugeConfig → ℂ)) {d : ℕ}

theorem jointCoefficient_from_choice
    (hc : ∀ k ≤ d, ∀ B : Matrix (Fin k) r.slots ℂ, ∃ F, jointCoefficient r B F ∈ M)
    (j : ℕ) (hj : j ≤ d) : jointIncluded r M j := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro B F
    obtain ⟨G,hG⟩ := hc j hj B
    match j with
    | 0 =>
      have he : F = G := by ext i; exact Fin.elim0 i
      rwa [he]
    | 1 =>
      rw [jointCoefficient_odd r _ _ (by decide)]
      exact M.zero_mem
    | k+2 =>
      have hl := ih k (by omega) (by omega)
      have hm := M.sub_mem (jointCoefficient_mod M hl B F) (jointCoefficient_mod M hl B G)
      simpa only [sub_sub_sub_cancel_right,sub_add_cancel] using M.add_mem hm hG

theorem originalJoint_bare {k : ℕ} (B : Matrix (Fin k) r.slots ℂ) :
    jointCoefficient r B 0 = fun U => originalProduct r U B :=
  funext fun U => originalJoint_decoupled r U B

theorem original_corrected_span (r : ActualU1FiniteRegulator)
    (M : Submodule ℂ (r.gaugeConfig → ℂ)) (d : ℕ) :
    (∀ k ≤ d, ∀ B : Matrix (Fin k) r.slots ℂ, (fun U => originalProduct r U B) ∈ M) ↔
    (∀ k ≤ d, ∀ B : Matrix (Fin k) r.slots ℂ, (fun U => originalCorrected r U B) ∈ M) := by
  constructor
  · intro h k hk B
    refine jointCoefficient_from_choice M (d := d) ?_ k hk B B
    intro j hj D
    exact ⟨0,by rw [originalJoint_bare]; exact h j hj D⟩
  intro h k hk B
  rw [← originalJoint_bare]
  exact jointCoefficient_from_choice M (fun j hj D => ⟨D,h j hj D⟩) k hk B 0

theorem original_corrected_difference
    (h : ∀ k ≤ d, ∀ B : Matrix (Fin k) r.slots ℂ, (fun U => originalProduct r U B) ∈ M)
    (B : Matrix (Fin (d+2)) r.slots ℂ) :
    (fun U => originalCorrected r U B - originalProduct r U B) ∈ M := by
  have hl := jointCoefficient_from_choice M (d := d)
    (fun j hj D => ⟨0,by rw [originalJoint_bare]; exact h j hj D⟩) d le_rfl
  have he := jointCoefficient_mod M hl B B
  rw [originalJoint_bare] at he
  exact he

end XuGap

#print axioms XuGap.jointCoefficient_from_choice
#print axioms XuGap.originalJoint_bare
#print axioms XuGap.original_corrected_span
#print axioms XuGap.original_corrected_difference
