import TargetLabelMotion.Components

/-! A basis of the target labels modulo the symmetric coefficients. -/

namespace TargetLabelMotion
open Matrix Complex TargetReconstruction Paper
open scoped ComplexConjugate
noncomputable section

abbrev Index := {l : Field // oriented l}

def expand (a : Index → ℂ) : Field → ℂ := ∑ l, a l • unit l

def reduce (u : Field → ℂ) (l : Index) : ℂ :=
  match l.val with
  | .bilinear b => u (.bilinear b)
  | .strength ρ σ α => u (.strength ρ σ α) - u (.strength σ ρ α)

theorem at_index (a : Index → ℂ) (l : Index) : expand a l.val = a l := by
  rw [expand, Finset.sum_apply, Finset.sum_eq_single l]
  · simp [unit]
  · intro k _ ne
    have e : l.val ≠ k.val := fun h => ne (Subtype.ext h.symm)
    simp [unit,e]
  · simp

theorem outside (a : Index → ℂ) (l : Field) (n : ¬ oriented l) : expand a l = 0 := by
  rw [expand,Finset.sum_apply]
  apply Finset.sum_eq_zero
  intro k _
  have e : l ≠ k.val := by rintro rfl; exact n k.property
  simp [unit,e]

theorem direct_expansion (a : Index → ℂ) (h : symmetric (expand a)) : a = 0 := by
  funext l
  rw [Pi.zero_apply, ← at_index a l]
  rcases l with ⟨r | ⟨ρ,σ,α⟩,hr⟩
  · exact h.1 r
  · rw [h.2 ρ σ α]
    exact outside a _ (not_lt.mpr (le_of_lt hr))

theorem exchange (u : Field → ℂ) (ρ σ α : Fin 4) (lt : ρ < σ) :
    (u - expand (reduce u)) (.strength ρ σ α) = (u - expand (reduce u)) (.strength σ ρ α) := by
  have e := at_index (reduce u) ⟨.strength ρ σ α,lt⟩
  change expand (reduce u) (.strength ρ σ α) =
    u (.strength ρ σ α) - u (.strength σ ρ α) at e
  rw [Pi.sub_apply,Pi.sub_apply,e,outside _ _ (show ¬ oriented (.strength σ ρ α) from not_lt.mpr lt.le)]
  ring

theorem remainder (u : Field → ℂ) : symmetric (u - expand (reduce u)) := by
  constructor
  · intro r
    have e := at_index (reduce u) ⟨.bilinear r,trivial⟩
    change expand (reduce u) (.bilinear r) = u (.bilinear r) at e
    rw [Pi.sub_apply,e,sub_self]
  · intro ρ σ α
    rcases lt_trichotomy ρ σ with l | l | l
    · exact exchange u ρ σ α l
    · rw [l]
    · exact (exchange u σ ρ α l).symm

end
end TargetLabelMotion

#print axioms TargetLabelMotion.at_index
#print axioms TargetLabelMotion.outside
#print axioms TargetLabelMotion.direct_expansion
#print axioms TargetLabelMotion.exchange
#print axioms TargetLabelMotion.remainder
