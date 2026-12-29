import XuGap.OriginalShortLocalGramEntry851
namespace XuGap.NativeSchwartz
noncomputable section
open scoped BigOperators Matrix ComplexOrder
open Matrix
variable {I J:Type*}[Fintype I][Fintype J][DecidableEq I]
/-- Euclidean squared norm on the literal finite physical target. -/
def originalShortVecSq851 {K:Type*}[Fintype K](x:K→ℂ):ℝ:=∑ k,‖x k‖^2
theorem originalShortVecSq_dot851 {K:Type*}[Fintype K](x:K→ℂ):
    dotProduct (star x) x=((originalShortVecSq851 x:ℝ):ℂ):=by
  unfold dotProduct originalShortVecSq851
  rw [Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro k _
  apply Complex.ext
  · simp only [Pi.star_apply,Complex.star_def,Complex.mul_re,Complex.conj_re,Complex.conj_im,
      Complex.sq_norm,Complex.normSq_apply,Complex.ofReal_re]
    ring
  · simp only [Pi.star_apply,Complex.star_def,Complex.mul_im,Complex.conj_re,Complex.conj_im,Complex.ofReal_im]
    ring
/-- Actual ambient rectangular frame A=RS and embedded right inverse
K from the original compatible compressed map. Its adjoint norm
bound gives the target Gram floor, without a square ambient inverse. -/
theorem originalShortRectInverseFloor851 (A:Matrix I J ℂ)(K:Matrix J I ℂ)
    (c:ℝ)(hc:0<c)(hAK:A*K=1)
    (hNorm:∀ z:J→ℂ,originalShortVecSq851 (Kᴴ*ᵥz)≤c^2*originalShortVecSq851 z):
    (A*Aᴴ-(((c^2)⁻¹:ℝ):ℂ)•(1:Matrix I I ℂ)).PosSemidef:=by
  have hk:Kᴴ*Aᴴ=1:=by
    rw [←Matrix.conjTranspose_mul,hAK,Matrix.conjTranspose_one]
  refine ⟨?_,?_⟩
  · change (A*Aᴴ-(((c^2)⁻¹:ℝ):ℂ)•(1:Matrix I I ℂ))ᴴ=_
    rw [Matrix.conjTranspose_sub,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
      Matrix.conjTranspose_smul,Matrix.conjTranspose_one]
    simp
  · intro x
    have hx:Kᴴ*ᵥ(Aᴴ*ᵥx)=x:=by rw [Matrix.mulVec_mulVec,hk,Matrix.one_mulVec]
    have hh:=hNorm (Aᴴ*ᵥx)
    rw [hx] at hh
    have hcs:0<c^2:=sq_pos_of_pos hc
    have hfloor:(c^2)⁻¹*originalShortVecSq851 x≤originalShortVecSq851 (Aᴴ*ᵥx):=by
      rw [mul_comm,←div_eq_mul_inv]
      exact (div_le_iff₀ hcs).2 (by simpa [mul_comm] using hh)
    have hv:star x ᵥ* A=star (Aᴴ*ᵥx):=by
      rw [Matrix.star_mulVec,Matrix.conjTranspose_conjTranspose]
    rw [Matrix.sub_mulVec,dotProduct_sub,←Matrix.mulVec_mulVec,dotProduct_mulVec,hv,
      Matrix.smul_mulVec_assoc,Matrix.one_mulVec,dotProduct_smul,
      originalShortVecSq_dot851,originalShortVecSq_dot851]
    rw [smul_eq_mul,←Complex.ofReal_mul,←Complex.ofReal_sub]
    exact Complex.zero_le_real.mpr (sub_nonneg.mpr hfloor)
#print axioms originalShortVecSq_dot851
#print axioms originalShortRectInverseFloor851
end
end XuGap.NativeSchwartz
