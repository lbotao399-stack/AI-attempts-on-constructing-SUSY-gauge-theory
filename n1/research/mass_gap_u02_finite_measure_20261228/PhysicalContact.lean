import XuGap.OrderedReality

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure

/-!
# Moving the undivided contact to the actual site, spin and color rows
-/

variable {n k : ℕ}

def orderRow (u : Slot n → ℂ) : Row (slotCount n) := fun i => u ((slotOrder n).symm i)

def orderRows (f : Fin k → Slot n → ℂ) : Rows (slotCount n) k :=
  fun j => orderRow (f j)

def extendTest (f : Fin k → Slot n → ℂ) (u v : Slot n → ℂ) : Fin (k+2) → Slot n → ℂ :=
  Fin.addCases f ![u,v]

theorem ordered_extend (f : Fin k → Slot n → ℂ) (u v : Slot n → ℂ) :
    orderRows (extendTest f u v) = appendRows (orderRows f) (orderRow u) (orderRow v) := by
  funext a
  refine Fin.addCases ?_ ?_ a
  · intro i
    simp [orderRows,extendTest,append_left]
  · intro i
    rw [append_right]
    fin_cases i <;> simp [orderRows,extendTest]

theorem ordered_update (f : Fin k → Slot n → ℂ) (u : Slot n → ℂ) (j : Fin k) :
    orderRows (Function.update f j u) = Function.update (orderRows f) j (orderRow u) := by
  funext i
  by_cases h : i = j
  · subst i
    simp [orderRows]
  · simp [orderRows,h]

theorem ordered_dot (z u : Slot n → ℂ) : orderRow z ⬝ᵥ orderRow u = z ⬝ᵥ u :=
  Equiv.sum_comp (slotOrder n).symm (fun i => z i * u i)

theorem ordered_vec (z : Slot n → ℂ) (M : Op n) :
    orderRow (z ᵥ* M) = orderRow z ᵥ* orderedMatrix M := by
  funext j
  exact (Equiv.sum_comp (slotOrder n).symm (fun i => z i * M i ((slotOrder n).symm j))).symm

attribute [local instance] slot_nonzero

theorem field_contact [NeZero n] (β m : ℝ) (U : Config n) (ha : gaugeDensity β U ≠ 0)
    (f : Fin k → Slot n → ℂ) (u z : Slot n → ℂ) :
    fieldWord U m (k+2) (extendTest f u (z ᵥ* majoranaMatrix U m)) =
      (z ⬝ᵥ u) * fieldWord U m k f -
      ∑ j, (z ⬝ᵥ f j) * fieldWord U m k (Function.update f j u) := by
  have h := contact_all _ (orderRows f) (skew_majorana β U m ha) (orderRow u) (orderRow z)
  rw [← ordered_vec,← ordered_extend,ordered_dot] at h
  simp only [← ordered_update] at h
  have d (j : Fin k) : orderRow z ⬝ᵥ orderRows f j = z ⬝ᵥ f j := ordered_dot _ _
  simp only [d] at h
  exact h

#print axioms XuGap.OriginalMeasure.ordered_extend
#print axioms XuGap.OriginalMeasure.ordered_update
#print axioms XuGap.OriginalMeasure.ordered_dot
#print axioms XuGap.OriginalMeasure.ordered_vec
#print axioms XuGap.OriginalMeasure.field_contact

end XuGap.OriginalMeasure
