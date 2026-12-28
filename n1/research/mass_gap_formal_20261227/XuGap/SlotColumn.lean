import XuGap.SpinPowers
import XuGap.DottedContent
import XuGap.SpinLadder

/-!
# Selecting one odd dotted copy and one of its components

The selected map returns the entire copy. Evaluating on the selected
basis component recovers the original basis vector.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap

variable {V : Type} [AddCommGroup V] [Module ℂ V]
    {m n r : ℕ}

def dottedInclusion (E : BiSpin m n →ₗ[ℂ] V) (a : m = 0) (b : n = r) :
    BiSpin 0 r →ₗ[ℂ] V := by
  subst m
  subst n
  exact E

def slotColumn (E : BiSpin m n →ₗ[ℂ] V) (o : Bool)
    (j : Fin (m+1) × Fin (n+1)) (r : ℕ) (i : Fin (r+1)) : BiSpin 0 r →ₗ[ℂ] V :=
  if h : m = 0 ∧ n = r ∧ o = true ∧ j.2.val = i.val then
    dottedInclusion E h.1 h.2.1
  else 0

theorem slotColumn_same (E : BiSpin 0 n →ₗ[ℂ] V) (j i : Fin (n+1)) :
    slotColumn E true (0,j) n i = if j = i then E else 0 := by
  by_cases h : j = i
  · subst i
    simp [slotColumn,dottedInclusion]
  have e : j.val ≠ i.val := fun w => h (Fin.ext w)
  simp [slotColumn,e,h]

theorem slotColumn_recover (E : BiSpin m n →ₗ[ℂ] V)
    (j : Fin (m+1) × Fin (n+1)) (h : m = 0) (k : ℕ) (hk : n < k) :
    ∑ r ∈ Finset.range k, ∑ i, slotColumn E true j r i (dottedBasis r i) =
      E (Pi.basisFun ℂ _ j) := by
  subst m
  obtain ⟨u,v⟩ := j
  obtain rfl : u = 0 := by omega
  rw [Finset.sum_eq_single_of_mem n (Finset.mem_range.mpr hk)]
  · rw [Finset.sum_eq_single_of_mem v (Finset.mem_univ _)]
    · simp [slotColumn_same,dottedBasis,Pi.basisFun_apply]
    intro w _ hw
    simp [slotColumn_same,Ne.symm hw]
  intro r _ h
  simp [slotColumn,Ne.symm h]

#print axioms XuGap.slotColumn_same
#print axioms XuGap.slotColumn_recover

end XuGap
