import OriginalActualPrincipalPathPower851
import Mathlib.Tactic

/-! Actual physical A exponential row price gives the Neumann proof
matrix price; no independent weighted norm of T or inverse. -/
namespace XuGap.ActualPrincipalWeightedDefect851
open Matrix ActualPrincipalGramSpectral851 ActualPrincipalPathPower851
open scoped BigOperators
noncomputable section
variable {I J:Type}[Fintype I][DecidableEq I][Fintype J][DecidableEq J]

omit [DecidableEq I] [DecidableEq J] in
theorem actualWindowWeightedRow (A:Matrix I I ℝ)(e:J↪I)(d:I→I→ℝ)(ρ B:ℝ)
    (hrow:∀ i,∑ j:I,weightAbs d ρ A i j≤B)(i:J):
    ∑ j:J,weightAbs (fun x y=>d (e x) (e y)) ρ (actualWindow A e) i j≤B:=by
  have he: (∑ j:J,weightAbs (fun x y=>d (e x) (e y)) ρ (actualWindow A e) i j)=
      ∑ j∈Finset.univ.map e,weightAbs d ρ A (e i) j:=by
    rw [Finset.sum_map]
    rfl
  rw [he]
  exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun j _ _=>weightAbsNonneg d ρ A (e i) j)).trans (hrow (e i))

theorem actualWeightedDefectRow (A:Matrix I I ℝ)(d:I→I→ℝ)(ρ B M u:ℝ)
    (hzero:∀ i,d i i=0)(hB:0≤B)(hM:0<M)(hu:0≤u)
    (hrow:∀ i,∑ j:I,weightAbs d ρ A i j≤B)(i:I):
    ∑ j:I,weightAbs d ρ (actualResolventDefect A M u) i j≤1+B/M:=by
  have hh:0<M+u:=by linarith
  have h1:∀ j:I,weightAbs d ρ (actualResolventDefect A M u) i j≤
      (M+u)⁻¹*(M*(if i=j then 1 else 0)+weightAbs d ρ A i j):=by
    intro j
    unfold weightAbs actualResolventDefect
    rw [Matrix.smul_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,smul_eq_mul,abs_mul,abs_of_nonneg (inv_nonneg.mpr hh.le)]
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hh.le)
    by_cases h:i=j
    · subst j
      simp [hzero]
      exact (abs_sub _ _).trans (by rw [abs_of_nonneg hM.le])
    · simp [h]
  calc
    _≤∑ j:I,(M+u)⁻¹*(M*(if i=j then 1 else 0)+weightAbs d ρ A i j):=
      Finset.sum_le_sum (fun j _=>h1 j)
    _=(M+u)⁻¹*(M+(∑ j:I,weightAbs d ρ A i j)):=by
      rw [←Finset.mul_sum,Finset.sum_add_distrib,←Finset.mul_sum]
      simp
    _≤(M+u)⁻¹*(M+B):=mul_le_mul_of_nonneg_left (show M+(∑ j:I,weightAbs d ρ A i j)≤M+B by linarith [hrow i]) (inv_nonneg.mpr hh.le)
    _≤_:=by
      have hi:(M+u)⁻¹≤M⁻¹:=inv_anti₀ hM (by linarith)
      calc
        _≤M⁻¹*(M+B):=mul_le_mul_of_nonneg_right hi (by linarith)
        _=_:=by field_simp [hM.ne']

omit [DecidableEq I] in
theorem actualAllWindowWeightedDefectRows (A:Matrix I I ℝ)(e:J↪I)(d:I→I→ℝ)(ρ B M u:ℝ)
    (hzero:∀ i,d i i=0)(hB:0≤B)(hM:0<M)(hu:0≤u)
    (hrow:∀ i,∑ j:I,weightAbs d ρ A i j≤B)(i:J):
    ∑ j:J,weightAbs (fun x y=>d (e x) (e y)) ρ
      (actualResolventDefect (actualWindow A e) M u) i j≤1+B/M:=
  actualWeightedDefectRow _ _ ρ B M u (fun j=>hzero (e j)) hB hM hu (actualWindowWeightedRow A e d ρ B hrow) i

end
end XuGap.ActualPrincipalWeightedDefect851
#print axioms XuGap.ActualPrincipalWeightedDefect851.actualWindowWeightedRow
#print axioms XuGap.ActualPrincipalWeightedDefect851.actualWeightedDefectRow
#print axioms XuGap.ActualPrincipalWeightedDefect851.actualAllWindowWeightedDefectRows
