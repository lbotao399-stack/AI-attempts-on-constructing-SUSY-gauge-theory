import XuGap.NativeStationaryInheritanceWeight947
import Mathlib

/-! Original finite weighted matrix row/column algebra for the actual
stationary Gram correction. Entrywise positive cost only; matrix reads
retain all signs. Weight includes physical path reserve (1+d)e^(a d). -/
noncomputable section
namespace XuGap.ActualStationaryWeightedGramProduct948
open scoped BigOperators Matrix
open Matrix
open XuGap.NativeStationaryInheritanceWeight947
variable {I:Type*} [Fintype I] [DecidableEq I]

def cost (w:I→I→ℝ) (A:Matrix I I ℂ) (i j:I):ℝ:=w i j*‖A i j‖
def bound (w:I→I→ℝ) (A:Matrix I I ℂ) (C:ℝ):Prop:=
  (∀ i,∑ j,cost w A i j≤C)∧(∀ j,∑ i,cost w A i j≤C)

omit [Fintype I] [DecidableEq I] in
theorem rooted_submul (d:I→I→ℝ) (a:ℝ) (ha:0≤a)
    (hd:∀ i j,0≤d i j) (htri:∀ i j k,d i k≤d i j+d j k):
    ∀ i j k,rootedWeight a (d i k)≤rootedWeight a (d i j)*rootedWeight a (d j k) :=
  fun i j k=>(rootedWeight_mono a (d i k) (d i j+d j k) ha (hd i k) (htri i j k)).trans
    (rootedWeight_add a (d i j) (d j k) (hd i j) (hd j k))

omit [DecidableEq I] in
theorem matrix_cost_mul (w:I→I→ℝ) (hw:∀ i j,0≤w i j)
    (ht:∀ i j k,w i k≤w i j*w j k) (A B:Matrix I I ℂ) (i k:I):
    cost w (A*B) i k≤∑ j,cost w A i j*cost w B j k := by
  unfold cost
  rw [Matrix.mul_apply]
  calc
    _≤w i k*∑ j,‖A i j*B j k‖:=mul_le_mul_of_nonneg_left (norm_sum_le _ _) (hw _ _)
    _=∑ j,w i k*‖A i j*B j k‖:=by rw [Finset.mul_sum]
    _≤_:=by
      apply Finset.sum_le_sum
      intro j _
      calc
        _≤(w i j*w j k)*‖A i j*B j k‖:=mul_le_mul_of_nonneg_right (ht _ _ _) (norm_nonneg _)
        _=w i j*‖A i j‖*(w j k*‖B j k‖):=by rw [norm_mul]; ring

omit [DecidableEq I] in
theorem matrix_bound_mul (w:I→I→ℝ) (hw:∀ i j,0≤w i j)
    (ht:∀ i j k,w i k≤w i j*w j k) (A B:Matrix I I ℂ) (C D:ℝ)
    (hC:0≤C) (hD:0≤D) (hA:bound w A C) (hB:bound w B D):
    bound w (A*B) (C*D) := by
  have hpos (M:Matrix I I ℂ) (i j:I):0≤cost w M i j:=mul_nonneg (hw _ _) (norm_nonneg _)
  constructor
  · intro i
    calc
      _≤∑ k,∑ j,cost w A i j*cost w B j k:=Finset.sum_le_sum fun k _=>matrix_cost_mul w hw ht A B i k
      _=∑ j,cost w A i j*(∑ k,cost w B j k):=by rw [Finset.sum_comm]; simp_rw [Finset.mul_sum]
      _≤∑ j,cost w A i j*D:=Finset.sum_le_sum fun j _=>mul_le_mul_of_nonneg_left (hB.1 j) (hpos _ _ _)
      _≤C*D:=by rw [←Finset.sum_mul]; exact mul_le_mul_of_nonneg_right (hA.1 i) hD
  · intro k
    calc
      _≤∑ i,∑ j,cost w A i j*cost w B j k:=Finset.sum_le_sum fun i _=>matrix_cost_mul w hw ht A B i k
      _=∑ j,(∑ i,cost w A i j)*cost w B j k:=by rw [Finset.sum_comm]; simp_rw [Finset.sum_mul]
      _≤∑ j,C*cost w B j k:=Finset.sum_le_sum fun j _=>mul_le_mul_of_nonneg_right (hA.2 j) (hpos _ _ _)
      _≤C*D:=by rw [←Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (hB.2 k) hC

end XuGap.ActualStationaryWeightedGramProduct948
end
#print axioms XuGap.ActualStationaryWeightedGramProduct948.rooted_submul
#print axioms XuGap.ActualStationaryWeightedGramProduct948.matrix_cost_mul
#print axioms XuGap.ActualStationaryWeightedGramProduct948.matrix_bound_mul
