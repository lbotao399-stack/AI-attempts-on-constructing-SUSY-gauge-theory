import OriginalActualSelectedRowsScoreJets432
import OriginalActualSelectedCovarianceDerived851
import Mathlib.Tactic
/-! Actual selected covariance lower floor implies true inverse
row/column cap without independently postulating Q. -/
noncomputable section
open Matrix
open scoped Matrix.Norms.L2Operator BigOperators
namespace XuGap.OriginalActualSelectedInverseGap432
open ActualSelectedCovarianceDerived851 ActualPrincipalGramSpectral851
 ActualPrincipalPathPower851 OriginalActualHeldScorePrice432
 OriginalActualSelectedWeightedCovariance432
variable {I:Type} [Fintype I] [DecidableEq I]

theorem inverse_cap_from_floor (C:Matrix I I ℝ) (m:ℝ) (hm:0<m)
    (hL:(C-m•(1:Matrix I I ℝ)).PosSemidef):
    (m⁻¹•(1:Matrix I I ℝ)-C⁻¹).PosSemidef:=by
  have hC:=actualPositiveFromFloor C m hm hL
  let U:Matrix I I ℝ:=hC.1.eigenvectorUnitary
  let d:I→ℝ:=hC.1.eigenvalues
  have U1:star U*U=1:=Unitary.coe_star_mul_self hC.1.eigenvectorUnitary
  have U2:U*star U=1:=Unitary.coe_mul_star_self hC.1.eigenvectorUnitary
  have hd:star U*C*U=diagonal d:=by
    simpa [U,d,Function.comp_def,Unitary.conjStarAlgAut_star_apply] using hC.1.conjStarAlgAut_star_eigenvectorUnitary
  have h:=hL.conjTranspose_mul_mul_same U
  change (star U*(C-m•(1:Matrix I I ℝ))*U).PosSemidef at h
  have he:star U*(C-m•(1:Matrix I I ℝ))*U=star U*C*U-m•(star U*U):=by
    rw [Matrix.mul_sub,Matrix.sub_mul,mul_smul_comm,Matrix.mul_one,smul_mul_assoc]
  rw [he,U1,hd,←diagonal_one,←diagonal_smul,diagonal_sub] at h
  have hdlo:∀ i,m≤d i:=by
    intro i
    have hh:=posSemidef_diagonal_iff.mp h i
    simp only [Pi.smul_apply,smul_eq_mul,mul_one] at hh
    linarith
  have hp:∀ i,0<d i:=fun i=>hm.trans_le (hdlo i)
  have hCQ:diagonal d*(star U*C⁻¹*U)=1:=by
    rw [←hd]
    calc
      _=star U*C*(U*star U)*C⁻¹*U:=by noncomm_ring
      _=star U*(C*C⁻¹)*U:=by rw [U2,mul_one]; noncomm_ring
      _=1:=by rw [Matrix.mul_nonsing_inv C ((Matrix.isUnit_iff_isUnit_det _).mp hC.isUnit),Matrix.mul_one,U1]
  have hD:diagonal d*diagonal (fun i=>(d i)⁻¹)=1:=by
    simp only [diagonal_mul_diagonal]
    ext i j
    by_cases h:i=j
    · subst j; simp [(hp i).ne']
    · simp [h]
  have hread:star U*C⁻¹*U=diagonal (fun i=>(d i)⁻¹):=Matrix.right_inv_eq_right_inv hCQ hD
  have hh:∀ i,(d i)⁻¹≤m⁻¹:=fun i=>inv_anti₀ hm (hdlo i)
  have hdiag:(diagonal (fun i=>m⁻¹-(d i)⁻¹)).PosSemidef:=
    posSemidef_diagonal_iff.mpr fun i=>sub_nonneg.mpr (hh i)
  have hback:=hdiag.mul_mul_conjTranspose_same U
  change (U*diagonal (fun i=>m⁻¹-(d i)⁻¹)*star U).PosSemidef at hback
  have hde:diagonal (fun i=>m⁻¹-(d i)⁻¹)=
      m⁻¹•(1:Matrix I I ℝ)-diagonal (fun i=>(d i)⁻¹):=by
    ext i j
    by_cases h:i=j
    · subst j; simp
    · simp [h]
  rw [hde,←hread,Matrix.mul_sub,Matrix.sub_mul,mul_smul_comm,Matrix.mul_one,smul_mul_assoc] at hback
  have hq':U*(star U*C⁻¹*U)*star U=C⁻¹:=by
    calc
      _=(U*star U)*C⁻¹*(U*star U):=by noncomm_ring
      _=C⁻¹:=by rw [U2,Matrix.one_mul,Matrix.mul_one]
  rwa [hq',U2] at hback

theorem actual_inverse_rc_from_selected_floor (C:Matrix I I ℝ) (m:ℝ) (hm:0<m)
    (hL:(C-m•(1:Matrix I I ℝ)).PosSemidef):
    RC C⁻¹ ((Fintype.card I:ℝ)*m⁻¹):=by
  have hC:=actualPositiveFromFloor C m hm hL
  have hcap:=inverse_cap_from_floor C m hm hL
  have hnorm:=actualPositiveMatrixNorm C⁻¹ m⁻¹ (inv_nonneg.mpr hm.le) hC.inv.posSemidef hcap
  exact actual_selected_inverse_entry_rc _ _ (inv_nonneg.mpr hm.le) (fun i j=>(actualOpEntry C⁻¹ i j).trans hnorm)

end XuGap.OriginalActualSelectedInverseGap432
#print axioms XuGap.OriginalActualSelectedInverseGap432.inverse_cap_from_floor
#print axioms XuGap.OriginalActualSelectedInverseGap432.actual_inverse_rc_from_selected_floor
