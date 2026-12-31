import ActualHistoryUniformMetric432
import Mathlib.Data.Int.Order.Units
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! Finite determinant/adjugate bounds with the actual matrix
entry norm used by the physical analytic metric. No incompatible
choice of matrix norm. Bounds are uniform in the fixed exterior
index type and will be applied to actual modified H and contour. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped BigOperators Matrix

theorem actualHistoryMatrixDetEntryBound432
    {K:Type}[Fintype K][DecidableEq K](A:Matrix K K ℂ)(C:ℝ)
    (hC:0≤C)(hA:∀i j,‖A i j‖≤C):
    ‖A.det‖≤(Nat.factorial (Fintype.card K):ℝ)*C^(Fintype.card K):=by
  rw [Matrix.det_apply']
  calc
    _≤∑σ:Equiv.Perm K,‖(((Equiv.Perm.sign σ:ℤˣ):ℤ):ℂ) *(∏i:K,A (σ i) i)‖:=norm_sum_le _ _
    _≤∑σ:Equiv.Perm K,C^(Fintype.card K):=by
      apply Finset.sum_le_sum
      intro σ _
      have hs:|((Equiv.Perm.sign σ:ℤˣ):ℤ)|=1:=
        Int.isUnit_iff_abs_eq.mp (Equiv.Perm.sign σ).isUnit
      have hsR:|(((Equiv.Perm.sign σ:ℤˣ):ℤ):ℝ)|=1:=by exact_mod_cast hs
      rw [norm_mul,Complex.norm_intCast,hsR,one_mul,norm_prod]
      rw [←show (∏i:K,C)=C^(Fintype.card K) by simp]
      exact Finset.prod_le_prod (fun i _=>norm_nonneg _) (fun i _=>hA (σ i) i)
    _=_:=by simp [nsmul_eq_mul,Fintype.card_perm]

/-- A full determinant with one replacement column is a valid
slightly looser adjugate bound; no minor enumeration needed. -/
theorem actualHistoryMatrixAdjugateEntryBound432
    {K:Type}[Fintype K][DecidableEq K](A:Matrix K K ℂ)(C:ℝ)
    (hC:0≤C)(hA:∀i j,‖A i j‖≤C)(i j:K):
    ‖A.adjugate i j‖≤(Nat.factorial (Fintype.card K):ℝ)*(max C 1)^(Fintype.card K):=by
  rw [Matrix.adjugate_apply,Matrix.cramer_apply]
  apply actualHistoryMatrixDetEntryBound432
  · exact hC.trans (le_max_left _ _)
  · intro a b
    by_cases hb:b=i
    · simp [Matrix.updateCol,hb]
      split <;> simp [le_max_right _ _,show 0≤max C 1 from hC.trans (le_max_left _ _)]
    · simpa [Matrix.updateCol,hb] using (hA a b).trans (le_max_left C 1)

theorem actualHistoryMatrixInverseEntryBound432
    {K:Type}[Fintype K][DecidableEq K](A:Matrix K K ℂ)(C d:ℝ)
    (hC:0≤C)(hd:0<d)(hD:d≤‖A.det‖)(hA:∀i j,‖A i j‖≤C)(i j:K):
    ‖A⁻¹ i j‖≤(Nat.factorial (Fintype.card K):ℝ)*(max C 1)^(Fintype.card K)/d:=by
  rw [Matrix.nonsing_inv_apply,Ring.inverse_eq_inv,Matrix.smul_apply,smul_eq_mul,norm_mul,norm_inv]
  calc
    _=‖A.adjugate i j‖/‖A.det‖:=by ring
    _≤_:=div_le_div₀ (by positivity)
      (actualHistoryMatrixAdjugateEntryBound432 A C hC hA i j) hd hD

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualHistoryMatrixDetEntryBound432
#print axioms Step17Source.Occupied.HardTwo.actualHistoryMatrixInverseEntryBound432
