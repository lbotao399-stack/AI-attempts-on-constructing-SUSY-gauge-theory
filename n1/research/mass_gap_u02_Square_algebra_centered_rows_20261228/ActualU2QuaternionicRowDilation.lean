import XuGap.ActualU2QuaternionicMatrixAlgebra
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Matrix.Block
namespace XuGap.ActualU2QuaternionicRowDilation
noncomputable section
open scoped Matrix BigOperators ComplexOrder
open ActualU2PairPfStandard ActualU2QuaternionicMatrixAlgebra
variable {r s:ℕ}
abbrev QRows (r s:ℕ):=Matrix (PairIndex r) (PairIndex s) ℂ
def qRect (F:QRows r s):QRows r s:=Jstd r*F.map star*(Jstd s)ᴴ
theorem qRect_adjoint (F:QRows r s):qRect Fᴴ=(qRect F)ᴴ := by
  unfold qRect
  rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]
  have h:(Fᴴ).map star=(F.map star)ᴴ := by ext i j; simp
  rw [h]
  exact Matrix.mul_assoc _ _ _
theorem qRect_mul {t:ℕ} (F:QRows r s) (G:QRows s t):qRect (F*G)=qRect F*qRect G := by
  unfold qRect
  have hm:(F*G).map star=F.map star*G.map star:=Matrix.map_mul (L:=F) (M:=G) (f:=starRingEnd ℂ)
  rw [hm]
  calc
    _ = Jstd r*F.map star*((Jstd s)ᴴ*Jstd s)*G.map star*(Jstd t)ᴴ := by rw [Jstd_unitary_left,Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = _ := by simp only [Matrix.mul_assoc]
theorem qRect_real_scale (F:QRows r s) (a:ℝ):qRect ((a:ℂ) • F)=(a:ℂ) • qRect F := by
  unfold qRect
  have hh:((a:ℂ) • F).map star=(a:ℂ) • F.map star := by
    ext i j
    simp [Matrix.smul_apply,star_mul]
  rw [hh,Matrix.mul_smul,Matrix.smul_mul]
theorem qTransform_sub (A B:QMat r):qTransform (A-B)=qTransform A-qTransform B := by
  unfold qTransform
  have h:(A-B).map star=A.map star-B.map star := by ext i j; simp
  rw [h,mul_sub,sub_mul]
theorem qTransform_of_rect_gram (F:QRows r s) (h:qRect F=F):
    qTransform (F*Fᴴ)=F*Fᴴ := by
  change qRect (F*Fᴴ)=_
  rw [qRect_mul,qRect_adjoint,h]
theorem actual_row_dilation_of_positive (F:QRows r s) (h:qRect F=F) (a:ℝ)
    (ha:(1-(a:ℂ)^2 • (F*Fᴴ)).PosSemidef):
    ∃ S:QMat r,qTransform S=S ∧
      Matrix.fromCols ((a:ℂ) • F) S*(Matrix.fromCols ((a:ℂ) • F) S)ᴴ=1 := by
  let G:QMat r:=1-(a:ℂ)^2 • (F*Fᴴ)
  let S:=ha.sqrt
  have hG:qTransform G=G := by
    unfold G
    rw [qTransform_sub,qTransform_one]
    have hh:qTransform ((a:ℂ)^2 • (F*Fᴴ))=(a:ℂ)^2 • (F*Fᴴ) := by
      change qRect ((a:ℂ)^2 • (F*Fᴴ))=_
      rw [←Complex.ofReal_pow,qRect_real_scale]
      rw [show qRect (F*Fᴴ)=F*Fᴴ from qTransform_of_rect_gram F h,Complex.ofReal_pow]
    rw [hh]
  refine ⟨S,qTransform_sqrt G ha hG,?_⟩
  have hs:Sᴴ=S:=ha.posSemidef_sqrt.isHermitian
  have hss:S*S=G:=ha.sqrt_mul_self
  have hm:Matrix.fromCols ((a:ℂ) • F) S*(Matrix.fromCols ((a:ℂ) • F) S)ᴴ=
      ((a:ℂ) • F)*((a:ℂ) • F)ᴴ+S*Sᴴ := by
    rw [Matrix.conjTranspose_fromCols_eq_fromRows_conjTranspose,Matrix.fromCols_mul_fromRows]
  rw [hm,hs,hss,Matrix.conjTranspose_smul]
  have hstar:star (a:ℂ)=(a:ℂ):=Complex.conj_ofReal a
  rw [hstar,Matrix.smul_mul,Matrix.mul_smul,smul_smul]
  unfold G
  rw [←pow_two]
  abel
#print axioms qRect_adjoint
#print axioms qRect_mul
#print axioms qRect_real_scale
#print axioms qTransform_sub
#print axioms qTransform_of_rect_gram
#print axioms actual_row_dilation_of_positive
end
end XuGap.ActualU2QuaternionicRowDilation
