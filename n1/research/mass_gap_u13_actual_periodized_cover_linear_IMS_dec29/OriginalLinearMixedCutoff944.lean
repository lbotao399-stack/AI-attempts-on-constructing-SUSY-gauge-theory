import Mathlib

/-! Actual mixed fine/coarse linear curvature map: rectangular
Schur row×column product, then localization commutator for one
common coarse-scaled cutoff. Original Mf rows scale L^-2 and
columns L^2, so no stage L or volume loss. -/
namespace XuGap
noncomputable section
open scoped BigOperators
variable {I J E F:Type*} [Fintype I] [Fintype J]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem originalMixedSchurEnergy944 (K:I→J→E→L[ℝ] F) (v:J→E) (R C:ℝ)
    (hR:0≤R)
    (hr:∀ i,∑ j,‖K i j‖≤R) (hc:∀ j,∑ i,‖K i j‖≤C) :
    ∑ i:I,‖∑ j:J,K i j (v j)‖^2 ≤ (R*C)*∑ j:J,‖v j‖^2 := by
  have hpt (i:I) : ‖∑ j:J,K i j (v j)‖^2≤R*(∑ j:J,‖K i j‖*‖v j‖^2) := by
    have hnorm : ‖∑ j:J,K i j (v j)‖≤∑ j:J,‖K i j‖*‖v j‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum (fun j _=>(K i j).le_opNorm _))
    have hh : ‖∑ j:J,K i j (v j)‖^2≤(∑ j:J,‖K i j‖*‖v j‖)^2 :=
      pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    have hCS := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun j:J=>Real.sqrt ‖K i j‖) (fun j:J=>Real.sqrt ‖K i j‖*‖v j‖)
    have he (j:J) : Real.sqrt ‖K i j‖*(Real.sqrt ‖K i j‖*‖v j‖)=‖K i j‖*‖v j‖ := by
      rw [←mul_assoc,Real.mul_self_sqrt (norm_nonneg _)]
    simp only [he,mul_pow,Real.sq_sqrt (norm_nonneg _)] at hCS
    exact hh.trans (hCS.trans (mul_le_mul_of_nonneg_right (hr i) (Finset.sum_nonneg (fun j _=>mul_nonneg (norm_nonneg _) (sq_nonneg _)))))
  calc
    _≤∑ i:I,R*∑ j:J,‖K i j‖*‖v j‖^2:=Finset.sum_le_sum (fun i _=>hpt i)
    _=R*∑ j:J,(∑ i:I,‖K i j‖)*‖v j‖^2:=by
      rw [←Finset.mul_sum,Finset.sum_comm]
      simp_rw [Finset.sum_mul]
    _≤R*∑ j:J,C*‖v j‖^2:=mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum (fun j _=>mul_le_mul_of_nonneg_right (hc j) (sq_nonneg _))) hR
    _=_:=by rw [←Finset.mul_sum]; ring

def originalMixedCutoffComm944 (K:I→J→E→L[ℝ] F) (χf:I→ℝ) (χc:J→ℝ) :
    I→J→E→L[ℝ] F:=fun i j=>(χf i-χc j) • K i j

omit [Fintype I] in
theorem originalMixedCutoffRead944 (K:I→J→E→L[ℝ] F) (χf:I→ℝ) (χc:J→ℝ) (v:J→E) (i:I):
    (∑ j:J,originalMixedCutoffComm944 K χf χc i j (v j)) =
      χf i • (∑ j:J,K i j (v j)) - ∑ j:J,K i j (χc j • v j) := by
  unfold originalMixedCutoffComm944
  simp only [ContinuousLinearMap.smul_apply,ContinuousLinearMap.sub_apply,sub_smul,Finset.sum_sub_distrib,
    Finset.smul_sum,map_smul]

theorem originalMixedCutoffEnergy944 (K:I→J→E→L[ℝ] F)
    (χf:I→ℝ) (χc:J→ℝ) (d:I→J→ℝ)
    (ell L C:ℝ) (hell:0<ell) (hL:0<L) (hC:0≤C)
    (hχ:∀ i j,|χf i-χc j|≤d i j/ell)
    (hr:∀ i,∑ j,d i j*‖K i j‖≤C/L^2)
    (hc:∀ j,∑ i,d i j*‖K i j‖≤C*L^2)
    (v:J→E):
    ∑ i:I,‖χf i • (∑ j:J,K i j (v j)) - ∑ j:J,K i j (χc j • v j)‖^2
      ≤ (C/ell)^2*∑ j:J,‖v j‖^2 := by
  let H:=originalMixedCutoffComm944 K χf χc
  have hpt:∀ i j,‖H i j‖≤ell⁻¹*(d i j*‖K i j‖):=by
    intro i j
    unfold H originalMixedCutoffComm944
    refine (norm_smul_le (χf i-χc j) (K i j)).trans ?_
    rw [Real.norm_eq_abs]
    have he:=mul_le_mul_of_nonneg_right (hχ i j) (norm_nonneg (K i j))
    rw [div_eq_mul_inv,mul_comm (d i j) ell⁻¹,mul_assoc] at he
    exact he
  have hrow:∀ i,∑ j,‖H i j‖≤ell⁻¹*(C/L^2):=by
    intro i
    calc
      _≤∑ j,ell⁻¹*(d i j*‖K i j‖):=Finset.sum_le_sum fun j _=>hpt i j
      _≤_:=by rw [←Finset.mul_sum];exact mul_le_mul_of_nonneg_left (hr i) (inv_nonneg.mpr hell.le)
  have hcol:∀ j,∑ i,‖H i j‖≤ell⁻¹*(C*L^2):=by
    intro j
    calc
      _≤∑ i,ell⁻¹*(d i j*‖K i j‖):=Finset.sum_le_sum fun i _=>hpt i j
      _≤_:=by rw [←Finset.mul_sum];exact mul_le_mul_of_nonneg_left (hc j) (inv_nonneg.mpr hell.le)
  have hh:=originalMixedSchurEnergy944 H v _ _ (by positivity) hrow hcol
  have he:ell⁻¹*(C/L^2)*(ell⁻¹*(C*L^2))=(C/ell)^2:=by
    field_simp [hell.ne',hL.ne'];ring
  rw [he] at hh
  simpa only [H,originalMixedCutoffRead944] using hh

#print axioms originalMixedSchurEnergy944
#print axioms originalMixedCutoffRead944
#print axioms originalMixedCutoffEnergy944
end
end XuGap
