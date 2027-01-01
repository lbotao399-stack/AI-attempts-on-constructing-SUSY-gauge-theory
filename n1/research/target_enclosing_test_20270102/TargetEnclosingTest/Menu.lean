import TargetEnclosingTest.Recover

/-! The same list of at most 3n+1 proper frames handles every configuration. Three exceptional frames per vector suffice, including when other vectors coincide with it. -/

namespace TargetEnclosingTest
noncomputable section
open GoT Filter Topology
open scoped SchwartzMap LineDeriv ContDiff
local notation "I4" => Fin 4
local notation "Tst" => GoT.Test
def menu (J : Type*) [Fintype J] := 3*Fintype.card J + 1

def frame {k : ℕ} (i : Fin k) := turn (parameter i)

theorem simultaneous (J : Type*) [Fintype J] :
    ∃ δ : ℝ, 0 < δ ∧ ∀ v : J → E4,
      ∃ i : Fin (menu J), ∀ j, δ*‖v j‖ ≤ |frame i (v j) 0| := by
  obtain ⟨δ,p,h⟩ := threshold (menu J)
  refine ⟨δ,p,?_⟩
  intro v
  let bad (j : J) := Finset.univ.filter fun i : Fin (menu J) =>
    |frame i (v j) 0| < δ*‖v j‖
  have small (j : J) : (bad j).card ≤ 3 := by
    by_contra! z
    have b : Fintype.card I4 ≤ Fintype.card (bad j) := by
      rw [Fintype.card_fin,Fintype.card_coe]
      exact z
    obtain ⟨u⟩ := Function.Embedding.nonempty_of_card_le b
    have f (i : I4) := (Finset.mem_filter.mp (u i).property).2
    have a : v j ≠ 0 := by
      intro e
      have q := f 0
      rw [e,norm_zero,mul_zero] at q
      exact (abs_nonneg _).not_gt q
    obtain ⟨i,l⟩ := h (fun i => (u i).val) (Subtype.val_injective.comp u.injective) (v j) a
    exact (f i).not_ge l
  have c : (Finset.univ.biUnion bad).card ≤ 3*Fintype.card J := by
    calc
      _ ≤ ∑ j, (bad j).card := Finset.card_biUnion_le
      _ ≤ ∑ _ : J, 3 := Finset.sum_le_sum fun j _ => small j
      _ = _ := by simp [mul_comm]
  by_contra! n
  have l : (Finset.univ : Finset (Fin (menu J))) ⊆ Finset.univ.biUnion bad := by
    intro i _
    obtain ⟨j,m⟩ := n i
    exact Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,Finset.mem_filter.mpr ⟨Finset.mem_univ _,m⟩⟩
  have e := (Finset.card_le_card l).trans c
  rw [Finset.card_univ,Fintype.card_fin,menu] at e
  exact Nat.not_succ_le_self _ e

end
end TargetEnclosingTest

#print axioms TargetEnclosingTest.menu
#print axioms TargetEnclosingTest.frame
#print axioms TargetEnclosingTest.simultaneous
