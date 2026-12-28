import XuGap.NativePairSiteGram947
import XuGap.NativeReflectedGrid947
namespace XuGap.NativeActualPairSiteKernel947
noncomputable section
open scoped Matrix InnerProductSpace BigOperators
open XuGap.NativePairSiteGram947 XuGap.NativePairSiteAlgebra947
open XuGap.ActualNativeColorReality
open XuGap.NativeReflectedGrid947 XuGap.ActualNativeQColor

def actualSitePairKernel {n:ℕ} [NeZero n]
    (u v:PiLp 2 (fun _:Grid n=>SC)) (x y:Grid n):ℝ:=
  (Matrix.trace (siteGram (u x) (v x))).re/2*
    ((Matrix.trace (siteGram (u y) (v y))).re/2)-
    (Matrix.trace (siteGram (u x) (v x)*siteGram (u y) (v y))).re/2

theorem actualSitePair_eq {n:ℕ} [NeZero n] (u v:PiLp 2 (fun _:Grid n=>SC)) (x y:Grid n):
    actualSitePairKernel u v x y=
      siteKernel (fun x=>‖u x‖^2) (fun x=>‖v x‖^2) (fun x=>sitePairB (u x) (v x)) x y:=by
  unfold actualSitePairKernel siteKernel
  rw [siteGram_trace_re,siteGram_trace_re,siteGram_product_trace_re]
  ring

theorem actualSitePair_nonnegative {n:ℕ} [NeZero n] (u v:PiLp 2 (fun _:Grid n=>SC)) (x y:Grid n):
    0≤actualSitePairKernel u v x y:=by
  rw [actualSitePair_eq]
  exact siteKernel_nonneg _ _ _ (fun _=>sq_nonneg _) (fun _=>sq_nonneg _)
    (fun z=>sitePairB_bessel (u z) (v z)) x y

/-- The actual two quaternionic lines of an orthonormal four
kernel frame. Sum is the original half-complex trace mass two.
A physical paired basis is obtained separately from native J
kernel stability and actual rank4. -/
theorem actualSitePair_total {n:ℕ} [NeZero n] (u v:PiLp 2 (fun _:Grid n=>SC))
    (hu:‖u‖=1) (hv:‖v‖=1) (h0:⟪u,v⟫_ℂ=0) (h1:(∑ x:Grid n,⟪u x,colorJ (v x)⟫_ℂ)=0):
    (∑ x:Grid n,∑ y:Grid n,actualSitePairKernel u v x y)=2:=by
  have ha:(∑ x:Grid n,‖u x‖^2)=1:=by rw [←PiLp.norm_sq_eq_of_L2,hu,one_pow]
  have hd:(∑ x:Grid n,‖v x‖^2)=1:=by rw [←PiLp.norm_sq_eq_of_L2,hv,one_pow]
  have hb:(∑ x:Grid n,sitePairB (u x) (v x))=0:=by
    apply PiLp.ext
    intro i
    let L : (PiLp 2 (fun _:Fin 2 => ℂ)) →ₗ[ℂ] ℂ := PiLp.projₗ 2 (fun _:Fin 2=>ℂ) i
    have h := map_sum L (fun x:Grid n=>sitePairB (u x) (v x)) Finset.univ
    change (∑ x:Grid n,sitePairB (u x) (v x)) i = ∑ x:Grid n,sitePairB (u x) (v x) i at h
    rw [h,PiLp.zero_apply]
    fin_cases i
    · change (∑ x:Grid n,⟪u x,v x⟫_ℂ)=0
      rw [←PiLp.inner_apply,h0]
    · change (∑ x:Grid n,⟪u x,colorJ (v x)⟫_ℂ)=0
      exact h1
  simp_rw [actualSitePair_eq]
  exact siteKernel_total _ _ _ ha hd hb

theorem actualSitePair_cap {n:ℕ} [NeZero n] (u v:PiLp 2 (fun _:Grid n=>SC))
    (C h:ℝ) (hu:∀x,‖u x‖≤C*h^2) (hv:∀x,‖v x‖≤C*h^2) (x y:Grid n):
    actualSitePairKernel u v x y≤4*C^4*h^8:=by
  have ha(z:Grid n):‖u z‖^2≤C^2*h^4:=
    (pow_le_pow_left₀ (norm_nonneg _) (hu z) 2).trans_eq (by ring)
  have hd(z:Grid n):‖v z‖^2≤C^2*h^4:=
    (pow_le_pow_left₀ (norm_nonneg _) (hv z) 2).trans_eq (by ring)
  rw [actualSitePair_eq]
  exact siteKernel_sharp_cap _ _ _ x y C h (fun _=>sq_nonneg _) (fun _=>sq_nonneg _) ha hd
    (siteTrace_product_nonneg _ _ _ (fun _=>sq_nonneg _) (fun _=>sq_nonneg _)
      (fun z=>sitePairB_bessel (u z) (v z)) x y)

end
end XuGap.NativeActualPairSiteKernel947
#print axioms XuGap.NativeActualPairSiteKernel947.actualSitePair_eq
#print axioms XuGap.NativeActualPairSiteKernel947.actualSitePair_nonnegative
#print axioms XuGap.NativeActualPairSiteKernel947.actualSitePair_total
#print axioms XuGap.NativeActualPairSiteKernel947.actualSitePair_cap
