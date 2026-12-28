import XuGap.NativeFourierParseval947
namespace XuGap.NativeFourierInverse947
noncomputable section
open scoped BigOperators InnerProductSpace
open Finset XuGap.NativeFourier947 XuGap.NativeFourierParseval947
variable {N:ℕ} [NeZero N] {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

def inverseTransform (w:Site (N:=N)→E) (x:Site (N:=N)) : E :=
  ((N:ℂ)^4)⁻¹ • ∑ k:Site (N:=N),character k x • w k

theorem transform_inverse (w:Site (N:=N)→E) (k:Site (N:=N)) :
    transform (inverseTransform w) k=w k := by
  classical
  unfold transform inverseTransform
  simp_rw [smul_smul,smul_sum,smul_smul]
  rw [Finset.sum_comm]
  have h (l:Site (N:=N)) : (∑ x:Site (N:=N),
      ((star (character k x)*((N:ℂ)^4)⁻¹)*character l x) • w l)=
      if k=l then w l else 0 := by
    rw [←Finset.sum_smul]
    have he : (∑ x:Site (N:=N),(star (character k x)*((N:ℂ)^4)⁻¹)*character l x)=
        ((N:ℂ)^4)⁻¹ * ∑ x:Site (N:=N),star (character k x)*character l x := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x hx; ring
    rw [he,character_orthogonal]
    by_cases hk:k=l
    · rw [if_pos hk,if_pos hk,inv_mul_cancel₀ (by exact pow_ne_zero _ (NeZero.ne _)),one_smul]
    · simp [hk]
  simp_rw [h]
  simp

theorem inverse_transform (v:Site (N:=N)→E) (x:Site (N:=N)) :
    inverseTransform (transform v) x=v x := by
  classical
  have hmain : (∑ k:Site (N:=N),character k x • transform v k)=((N:ℂ)^4) • v x := by
    unfold transform
    simp_rw [smul_sum,smul_smul]
    rw [Finset.sum_comm]
    have h (y:Site (N:=N)) : (∑ k:Site (N:=N),
        (character k x*star (character k y)) • v y)=
        if x=y then ((N:ℂ)^4) • v y else 0 := by
      rw [←Finset.sum_smul]
      have he : (∑ k:Site (N:=N),character k x*star (character k y))=
        if x=y then (N:ℂ)^4 else 0 := by
        simp_rw [character_symm _ x,character_symm _ y,mul_comm (character x _)]
        rw [character_orthogonal]
        by_cases h:x=y <;> simp [h,eq_comm]
      rw [he]
      by_cases hh:x=y <;> simp [hh]
    simp_rw [h]
    simp
  unfold inverseTransform
  rw [hmain,smul_smul,inv_mul_cancel₀ (pow_ne_zero _ (NeZero.ne (N:ℂ))),one_smul]

end
end XuGap.NativeFourierInverse947
#print axioms XuGap.NativeFourierInverse947.transform_inverse
#print axioms XuGap.NativeFourierInverse947.inverse_transform
