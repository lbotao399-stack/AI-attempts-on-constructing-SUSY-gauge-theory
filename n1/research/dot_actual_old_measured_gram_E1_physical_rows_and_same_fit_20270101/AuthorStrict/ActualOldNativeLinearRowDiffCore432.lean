import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
namespace Step17Source.Occupied.Marked
open scoped Matrix BigOperators
noncomputable section
theorem actualOldPhysicalLinearRowDiff432{I J:Type}[Fintype I][Fintype J]
    (L L0:Matrix I J ℝ)(k k0:J→ℝ)(i:I)(C D K0 E:ℝ)(hK:0≤K0)(hE:0≤E)
    (hRow:∑j,|L i j|≤C)(hDiff:∑j,|L i j-L0 i j|≤D)
    (hFlat:∀j,|k0 j|≤K0)(hLocal:∀j,L i j≠0→|k j-k0 j|≤E):
    |(L*ᵥk) i-(L0*ᵥk0) i|≤C*E+D*K0:=by
  have hval:(L*ᵥk) i-(L0*ᵥk0) i=
      (∑j,L i j*(k j-k0 j))+(∑j,(L i j-L0 i j)*k0 j):=by
    unfold Matrix.mulVec dotProduct
    rw [←Finset.sum_sub_distrib,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hval]
  have h1:|(∑j,L i j*(k j-k0 j))|≤C*E:=by
    calc
      _≤∑j,|L i j*(k j-k0 j)|:=Finset.abs_sum_le_sum_abs _ _
      _≤∑j,|L i j| *E:=by
        apply Finset.sum_le_sum
        intro j _
        by_cases h:L i j=0
        · simp [h]
        · rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (hLocal j h) (abs_nonneg _)
      _≤_:=by rw [←Finset.sum_mul];exact mul_le_mul_of_nonneg_right hRow hE
  have h2:|(∑j,(L i j-L0 i j)*k0 j)|≤D*K0:=by
    calc
      _≤∑j,|(L i j-L0 i j)*k0 j|:=Finset.abs_sum_le_sum_abs _ _
      _≤∑j,|L i j-L0 i j| *K0:=by
        apply Finset.sum_le_sum
        intro j _
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hFlat j) (abs_nonneg _)
      _≤_:=by rw [←Finset.sum_mul];exact mul_le_mul_of_nonneg_right hDiff hK
  exact (abs_add_le _ _).trans (add_le_add h1 h2)


end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldPhysicalLinearRowDiff432

