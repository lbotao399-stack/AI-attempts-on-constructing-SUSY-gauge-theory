import XuGap.NativeActualPairSiteKernel947
import XuGap.NativePairScalarGram947
namespace XuGap.NativePairComplexTrace947
noncomputable section
open scoped Matrix InnerProductSpace BigOperators
open XuGap.NativePairSiteGram947 XuGap.NativeActualPairSiteKernel947 XuGap.NativePairScalarGram947
open XuGap.NativeReflectedGrid947 XuGap.ActualNativeQColor XuGap.ActualNativeColorReality

theorem siteGram_trace_im (u v:SC):
    (Matrix.trace (siteGram u v)).im=0:=by
  rw [siteGram_form]
  exact gram4_trace_im (‖u‖^2) (‖v‖^2) ⟪u,v⟫_ℂ ⟪u,colorJ v⟫_ℂ

theorem siteGram_product_trace_im (u v u' v':SC):
    (Matrix.trace (siteGram u v*siteGram u' v')).im=0:=by
  rw [siteGram_form,siteGram_form]
  exact gram4_product_trace_im (‖u‖^2) (‖v‖^2) (‖u'‖^2) (‖v'‖^2)
    ⟪u,v⟫_ℂ ⟪u,colorJ v⟫_ℂ ⟪u',v'⟫_ℂ ⟪u',colorJ v'⟫_ℂ

def halfTrace (H:Matrix (Fin 4) (Fin 4) ℂ):ℂ:=Matrix.trace H/2

/-- Literal original complex half-trace Pair kernel is real.
No replacement by a modulus, square or independently chosen frame. -/
theorem actual_pair_complex_eq {n:ℕ} [NeZero n]
    (u v:PiLp 2 (fun _:Grid n=>SC)) (x y:Grid n):
    halfTrace (siteGram (u x) (v x))*halfTrace (siteGram (u y) (v y))-
      halfTrace (siteGram (u x) (v x)*siteGram (u y) (v y)) =
      (actualSitePairKernel u v x y:ℂ):=by
  apply Complex.ext
  · simp [halfTrace,actualSitePairKernel,Complex.div_re,Complex.mul_re,
      Complex.sub_re,siteGram_trace_im,siteGram_product_trace_im]
  · simp [halfTrace,Complex.div_im,Complex.mul_im,Complex.sub_im,
      siteGram_trace_im,siteGram_product_trace_im]

def weightedSiteGram {n:ℕ} [NeZero n] (u v:PiLp 2 (fun _:Grid n=>SC))
    (f:Grid n→ℂ):Matrix (Fin 4) (Fin 4) ℂ:=
  ∑ x, f x • siteGram (u x) (v x)

/-- Same weighted root matrix as the original Pair read; bilinear test
functions are unrestricted and are not modified by this identity. -/
theorem weighted_pair_complex {n:ℕ} [NeZero n]
    (u v:PiLp 2 (fun _:Grid n=>SC)) (f g:Grid n→ℂ):
    halfTrace (weightedSiteGram u v f)*halfTrace (weightedSiteGram u v g)-
      halfTrace (weightedSiteGram u v f*weightedSiteGram u v g)=
      ∑ x,∑ y, f x*g y*(actualSitePairKernel u v x y:ℂ):=by
  have htrace (H:Grid n→Matrix (Fin 4) (Fin 4) ℂ):
      halfTrace (∑ x, H x)=∑ x,halfTrace (H x):=by
    simp [halfTrace,Matrix.trace_sum,Finset.sum_div]
  have hsmul (c:ℂ) (H:Matrix (Fin 4) (Fin 4) ℂ):
      halfTrace (c • H)=c*halfTrace H:=by
    simp [halfTrace,Matrix.trace_smul,smul_eq_mul,mul_div_assoc]
  have hp:weightedSiteGram u v f*weightedSiteGram u v g=
      ∑ x:Grid n,∑ y:Grid n,(f x*g y) • (siteGram (u x) (v x)*siteGram (u y) (v y)):=by
    unfold weightedSiteGram
    rw [Finset.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro y _
    rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul]
  have hf:halfTrace (weightedSiteGram u v f)=
      ∑ x:Grid n,f x*halfTrace (siteGram (u x) (v x)):=by
    unfold weightedSiteGram
    rw [htrace]
    simp_rw [hsmul]
  have hg:halfTrace (weightedSiteGram u v g)=
      ∑ y:Grid n,g y*halfTrace (siteGram (u y) (v y)):=by
    unfold weightedSiteGram
    rw [htrace]
    simp_rw [hsmul]
  rw [hf,hg,hp,htrace]
  simp_rw [htrace,hsmul,Finset.sum_mul_sum]
  rw [←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro x _
  rw [←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro y _
  rw [←actual_pair_complex_eq]
  ring

end
end XuGap.NativePairComplexTrace947
#print axioms XuGap.NativePairComplexTrace947.siteGram_trace_im
#print axioms XuGap.NativePairComplexTrace947.siteGram_product_trace_im
#print axioms XuGap.NativePairComplexTrace947.actual_pair_complex_eq
#print axioms XuGap.NativePairComplexTrace947.weighted_pair_complex
