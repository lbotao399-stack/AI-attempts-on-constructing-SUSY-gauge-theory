import ActualOldNativeGaussianCovarianceUpperInvFloor432
import ActualOldNativeRealGaussianDiagonalTilt432
import ActualOldNativeGaussianRowColUpper432
/-! Exact diagonal endpoint-weight reserve from true actual covariance
row/column cap B. p,d nonnegative and 4p d_i B≤1 guarantee genuine
same precision Q/2−2pD PSD. Trace uses actual Cii≤B and no dimension. -/
namespace Step17Source.Occupied.Marked
open XuGap Matrix MeasureTheory
open scoped Matrix BigOperators
noncomputable section
variable {I:Type}[Fintype I][DecidableEq I]
theorem actualOldNativeGaussianDiagonalHalfReserve432(C:Matrix I I ℝ)(hC:C.PosDef)(B:ℝ)(hB:0<B)
    (hUpper:(B•(1:Matrix I I ℝ)-C).PosSemidef)(d:I→ℝ)(p:ℝ)(hp:0≤p)(hd:∀i,0≤d i)
    (hHit:∀i,4*p*d i*B≤1):
    ((2*p)•Matrix.diagonal d).PosSemidef ∧ ((1/2:ℝ)•C⁻¹-(2*p)•Matrix.diagonal d).PosSemidef:=by
  refine ⟨(Matrix.PosSemidef.diagonal hd).smul (by positivity :0≤2*p),?_⟩
  have hFloor:=actualOldNativeGaussianCovarianceUpperInvFloor432 C hC B hB hUpper
  let v:=fun i:I=>B⁻¹/2-2*p*d i
  have hv:∀i,0≤v i:=by
    intro i
    have he:(4*p*d i)≤B⁻¹:=by rw [←one_div]; exact (le_div_iff₀ hB).2 (hHit i)
    dsimp [v]
    linarith
  have hD:(Matrix.diagonal v).PosSemidef:=Matrix.PosSemidef.diagonal hv
  have hEq: (1/2:ℝ)•(C⁻¹-B⁻¹•(1:Matrix I I ℝ))+Matrix.diagonal v=(1/2:ℝ)•C⁻¹-(2*p)•Matrix.diagonal d:=by
    ext i j
    by_cases hij:i=j
    · subst j;simp [v,Matrix.one_apply];ring
    · simp [v,Matrix.one_apply,hij]
  rw [←hEq]
  exact (hFloor.smul (by norm_num :0≤(1/2:ℝ))).add hD

theorem actualOldNativeGaussianDiagonalMomentRowCap432(C:Matrix I I ℝ)(hC:C.PosDef)(B:ℝ)(hB:0<B)
    (hR:∀i:I,∑j:I,|C i j|≤B)(hCol:∀j:I,∑i:I,|C i j|≤B)
    (d:I→ℝ)(p:ℝ)(hp:0≤p)(hd:∀i,0≤d i)(hHit:∀i,4*p*d i*B≤1):
    (∫z,Real.exp (p*(∑i:I,d i*(z i)^2)) ∂originalGaussianMeasure944 C⁻¹)≤
      Real.exp (2*p*B*(∑i:I,d i)):=by
  have hUpper:=actualOldNativeGaussianRowColUpper432 C B hC.isHermitian hR hCol
  obtain ⟨hT,hHalf⟩:=actualOldNativeGaussianDiagonalHalfReserve432 C hC B hB hUpper d p hp hd hHit
  have hD(i:I):C i i≤B:=(le_abs_self _).trans ((Finset.single_le_sum (f:=fun j:I=>|C i j|)
    (fun _ _=>abs_nonneg _) (Finset.mem_univ i)).trans (hR i))
  apply (actualOldNativeGaussianDiagonalTiltMoment432 C hC d p hT hHalf).trans
  apply Real.exp_le_exp.mpr
  calc
    _≤2*p*(∑i:I,d i*B):=mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun i _=>mul_le_mul_of_nonneg_left (hD i) (hd i)) (by positivity)
    _=_:=by rw [←Finset.sum_mul];ring
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeGaussianDiagonalHalfReserve432
#print axioms Step17Source.Occupied.Marked.actualOldNativeGaussianDiagonalMomentRowCap432
