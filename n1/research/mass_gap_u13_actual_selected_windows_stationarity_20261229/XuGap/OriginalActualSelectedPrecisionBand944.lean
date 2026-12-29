import XuGap.OriginalActualSelectedFullGap944
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Data.Real.StarOrdered

/-! Original selected full precision and all literal principal windows
have the SAME coercive lower. Local guarded actual row inequalities
are the true supplier; no independently assumed positive covariance. -/
noncomputable section
namespace XuGap.MagneticGrid
open Matrix Finset
open scoped BigOperators Matrix
open XuGap.Sprint19
variable {I G R:Type*} [Fintype G] [DecidableEq G] [Fintype R]

omit [Fintype G] in
theorem originalActualFullPrecisionHermitian944 (w:Windows I G) (A:Rows G R):
    (originalActualFullPrecision944 w A).IsHermitian:=by
  unfold Matrix.IsHermitian
  ext x y
  simp only [Matrix.conjTranspose_apply,star_trivial,originalActualFullPrecision944,Matrix.of_apply]
  have hsum:(∑ r,w.coeff A r y*w.coeff A r x)=(∑ r,w.coeff A r x*w.coeff A r y):=by
    apply Finset.sum_congr rfl
    intro r _
    ring
  rw [hsum]
  by_cases h:x=y
  · subst y
    rfl
  · simp [h,Ne.symm h]

def actualSelectedGapConstant944 (B:ℝ) (J:ℕ):ℝ:=(1+2*B*(J:ℝ))⁻¹

theorem actualSelectedGapConstantPositive944 (B:ℝ) (J:ℕ) (hB:0≤B):
    0<actualSelectedGapConstant944 B J:=by
  unfold actualSelectedGapConstant944
  positivity

theorem originalActualSelectedPrecisionLower944 (w:Windows I G) (A:Rows G R)
    (B:ℝ) (J:ℕ) (hB:0≤B)
    (hactive:∀ v:G→ℝ,actualSelectedActiveMass944 w v≤
      2*B*(J:ℝ)*actualSelectedRowsEnergy944 w A v):
    (originalActualFullPrecision944 w A-actualSelectedGapConstant944 B J • (1:Matrix G G ℝ)).PosSemidef:=by
  let γ:=actualSelectedGapConstant944 B J
  have hγ:0<γ:=actualSelectedGapConstantPositive944 B J hB
  have hId:(γ • (1:Matrix G G ℝ)).IsHermitian:=by
    unfold Matrix.IsHermitian
    simp [Matrix.conjTranspose_smul]
  constructor
  · exact (originalActualFullPrecisionHermitian944 w A).sub hId
  · intro v
    have hgap:=originalActualSelectedFullGap944 w A v B J hB (hactive v)
    have hdiv:(∑ x:G,(v x)^2)/(1+2*B*(J:ℝ))≤v ⬝ᵥ ((originalActualFullPrecision944 w A)*ᵥv):=
      (div_le_iff₀ (by positivity : 0<1+2*B*(J:ℝ))).mpr (by simpa [mul_comm] using hgap)
    have hq:γ*(∑ x:G,(v x)^2)≤v ⬝ᵥ ((originalActualFullPrecision944 w A)*ᵥv):=by
      simpa [γ,actualSelectedGapConstant944,div_eq_mul_inv,mul_comm] using hdiv
    change 0≤star v ⬝ᵥ ((originalActualFullPrecision944 w A-γ • (1:Matrix G G ℝ))*ᵥv)
    rw [Matrix.sub_mulVec,dotProduct_sub,Matrix.smul_mulVec_assoc,Matrix.one_mulVec,dotProduct_smul]
    simp only [Pi.star_apply,star_trivial,smul_eq_mul,dotProduct,pow_two] at hq ⊢
    linarith

theorem originalActualSelectedPrincipalLower944 (w:Windows I G) (A:Rows G R)
    (B:ℝ) (J:ℕ) (hB:0≤B)
    (hactive:∀ v:G→ℝ,actualSelectedActiveMass944 w v≤
      2*B*(J:ℝ)*actualSelectedRowsEnergy944 w A v) (i:I):
    (w.gram A i-actualSelectedGapConstant944 B J • (1:Matrix (w.patch i) (w.patch i) ℝ)).PosSemidef:=by
  have h:= (originalActualSelectedPrecisionLower944 w A B J hB hactive).submatrix (fun x:w.patch i=>x.val)
  have he:(originalActualFullPrecision944 w A-actualSelectedGapConstant944 B J • (1:Matrix G G ℝ)).submatrix
      (fun x:w.patch i=>x.val) (fun y:w.patch i=>y.val)=
    w.gram A i-actualSelectedGapConstant944 B J • (1:Matrix (w.patch i) (w.patch i) ℝ):=by
    ext x y
    rw [originalActualPrincipalGram944 w A i]
    simp [Matrix.submatrix_apply,Matrix.one_apply,Subtype.ext_iff]
  rwa [he] at h

theorem originalActualSelectedPrincipalPosDef944 (w:Windows I G) (A:Rows G R)
    (B:ℝ) (J:ℕ) (hB:0≤B)
    (hactive:∀ v:G→ℝ,actualSelectedActiveMass944 w v≤
      2*B*(J:ℝ)*actualSelectedRowsEnergy944 w A v) (i:I):
    (w.gram A i).PosDef:=by
  let γ:=actualSelectedGapConstant944 B J
  have hγ:0<γ:=actualSelectedGapConstantPositive944 B J hB
  have hId: (γ • (1:Matrix (w.patch i) (w.patch i) ℝ)).PosDef:=by
    rw [←Matrix.diagonal_one,←Matrix.diagonal_smul]
    exact Matrix.posDef_diagonal_iff.mpr (fun _=>by simpa using hγ)
  have h:=hId.add_posSemidef (originalActualSelectedPrincipalLower944 w A B J hB hactive i)
  change (γ • (1:Matrix (w.patch i) (w.patch i) ℝ)+(w.gram A i-γ • 1)).PosDef at h
  rwa [add_sub_cancel] at h

#print axioms originalActualFullPrecisionHermitian944
#print axioms originalActualSelectedPrecisionLower944
#print axioms originalActualSelectedPrincipalLower944
#print axioms originalActualSelectedPrincipalPosDef944
end XuGap.MagneticGrid
