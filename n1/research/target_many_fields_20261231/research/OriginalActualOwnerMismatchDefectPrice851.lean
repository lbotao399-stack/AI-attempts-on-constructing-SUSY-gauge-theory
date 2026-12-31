import OriginalActualSixPhysicalRows851
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Actual (10.9) affected-anchor mismatch and norm defect price.
The physical input e,Y and carry are the actual evaluator. This
bounds an assigned finite roster, not a global norm charged each owner. -/
namespace XuGap.ActualOwnerMismatchDefectPrice851
open ActualSixPhysicalRows851
open scoped Matrix BigOperators
noncomputable section
variable {F B C K:Type} [Fintype F] [Fintype B] [Fintype C] [Fintype K]
 [DecidableEq C] (D:Rows F B C K)

theorem mismatchScalarBound (a b c g : Fin 2 → Fin 3 → ℝ) (v:ℝ)
    (hv:0≤v)(ha:∀ i j,|a i j|≤v)(hb:∀ i j,|b i j|≤g i j):
    |∑ i:Fin 2,∑ j:Fin 3,a i j*(b i j-c i j)|≤
      v*(∑ i:Fin 2,∑ j:Fin 3,(g i j+|c i j|)):=by
  calc
    _ ≤ ∑ i:Fin 2,|∑ j:Fin 3,a i j*(b i j-c i j)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i:Fin 2,∑ j:Fin 3,v*(g i j+|c i j|):=by
      apply Finset.sum_le_sum
      intro i _
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul]
      apply mul_le_mul (ha i j) _ (abs_nonneg _) hv
      calc
        _ ≤ |b i j|+|c i j|:=by simpa using abs_sub_le (b i j) 0 (c i j)
        _ ≤ _:=add_le_add_left (hb i j) _
    _ = _:=by simp only [Finset.mul_sum]

omit [Fintype C] [Fintype K] [DecidableEq C] in
theorem mismatchPointAbs (Vcap:ℝ)(hV:∀ q:CC C,|carry D q|≤Vcap)(q:C):
    |mismatchEnergy D q|≤
      Vcap*(∑ i:Fin 2,∑ c:Fin 3,((∑ p:InputRow F B,
        |D.M p (q,i,c)| * |eAll D p|)+|D.coarse (q,i,c)|)):=by
  have hv:0≤Vcap:=(abs_nonneg _).trans (hV (q,0,0))
  apply mismatchScalarBound (fun i c=>carry D (q,i,c))
    (fun i c=>(D.Mᵀ *ᵥ eAll D) (q,i,c))
    (fun i c=>D.coarse (q,i,c))
    (fun i c=>∑ p:InputRow F B,|D.M p (q,i,c)| * |eAll D p|) Vcap hv
  · intro i c
    exact hV (q,i,c)
  · intro i c
    unfold Matrix.mulVec dotProduct
    calc
      _ ≤ ∑ p:InputRow F B,|D.Mᵀ (q,i,c) p*eAll D p|:=Finset.abs_sum_le_sum_abs _ _
      _ = _:=by simp only [Matrix.transpose_apply,abs_mul]

theorem defectPointAbs (Vcap Bdef:ℝ)(hV:0≤Vcap)(_hB:0≤Bdef)
    (hCarry:∀ q:CC C,|carry D q|≤Vcap)
    (hRow:∀ q:CC C,∑ p:CC C,|defectMatrix D q p|≤Bdef)(q:C):
    |defectEnergy D q|≤3*Vcap^2*Bdef:=by
  have hcoord(k:CC C):|((defectMatrix D)*ᵥcarry D) k|≤Bdef*Vcap:=by
    unfold Matrix.mulVec dotProduct
    calc
      _ ≤ ∑ p:CC C,|defectMatrix D k p*carry D p|:=Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ p:CC C,|defectMatrix D k p| *Vcap:=by
        simp only [abs_mul]
        exact Finset.sum_le_sum (fun p _=>mul_le_mul_of_nonneg_left (hCarry p) (abs_nonneg _))
      _ ≤ _:=by rw [←Finset.sum_mul]; exact mul_le_mul_of_nonneg_right (hRow k) hV
  unfold defectEnergy
  rw [abs_div,abs_of_nonneg (show (0:ℝ)≤2 by norm_num)]
  apply (div_le_iff₀ (by norm_num:0<(2:ℝ))).2
  calc
    _ ≤ ∑ i:Fin 2,|∑ c:Fin 3,carry D (q,i,c)*
        ((defectMatrix D)*ᵥcarry D) (q,i,c)|:=Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i:Fin 2,∑ c:Fin 3,(Vcap*(Bdef*Vcap)):=by
      apply Finset.sum_le_sum
      intro i _
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      apply Finset.sum_le_sum
      intro c _
      rw [abs_mul]
      exact mul_le_mul (hCarry (q,i,c)) (hcoord (q,i,c)) (abs_nonneg _) hV
    _ = _:=by simp [Finset.sum_const,nsmul_eq_mul]; ring

omit [Fintype F] [Fintype B] [Fintype K] [DecidableEq C] in
theorem actualComplementNonnegative (k:K):0≤complementEnergy D k:=by
  unfold complementEnergy
  positivity
end
end XuGap.ActualOwnerMismatchDefectPrice851
#print axioms XuGap.ActualOwnerMismatchDefectPrice851.mismatchPointAbs
#print axioms XuGap.ActualOwnerMismatchDefectPrice851.defectPointAbs
#print axioms XuGap.ActualOwnerMismatchDefectPrice851.actualComplementNonnegative
