import XuGap.ActualNativeCenteredReduction
import XuGap.ActualNativeComplexOperator
namespace XuGap.ActualNativeGlobalCenter
noncomputable section
open Complex Filter Topology Set Metric
open XuGap.ActualNativeCenteredReduction XuGap.ActualNativeComplexOperator XuGap.MagneticSpin947
def globalApply (k:ℕ) (p:Fin 4→ℂ) (v:Spin):Spin:=
  filledApply k (fun i=>centerComplex (p i)) v

theorem centerIndex_shift (x:ℝ) (n:ℤ):
    centerIndex (x+(n:ℝ)*(2*Real.pi))=centerIndex x+n:=by
  unfold centerIndex
  have he:(x+(n:ℝ)*(2*Real.pi)+Real.pi)/(2*Real.pi)=
      (x+Real.pi)/(2*Real.pi)+(n:ℝ):=by field_simp [Real.pi_ne_zero];ring
  rw [he,Int.floor_add_intCast]

theorem centerComplex_period (z:ℂ) (n:ℤ):
    centerComplex (z+(n:ℂ)*(2*(Real.pi:ℂ)))=centerComplex z:=by
  unfold centerComplex
  have he:(z+(n:ℂ)*(2*(Real.pi:ℂ))).re=z.re+(n:ℝ)*(2*Real.pi):=by simp [Complex.mul_re]
  rw [he,centerIndex_shift]
  push_cast
  ring

theorem globalApply_periodic (k:ℕ) (p:Fin 4→ℂ) (v:Spin) (n:Fin 4→ℤ):
    globalApply k (fun j=>p j+(n j:ℂ)*(2*(Real.pi:ℂ))) v=globalApply k p v:=by
  unfold globalApply
  simp_rw [centerComplex_period]

theorem centerComplex_eq (z:ℂ) (hlo:-Real.pi≤z.re) (hhi:z.re<Real.pi):
    centerComplex z=z:=by
  have h: centerIndex z.re=0:=by
    unfold centerIndex
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_zero,zero_add]
    exact ⟨div_nonneg (by linarith) (by positivity),
      (div_lt_iff₀ (by positivity:0<2*Real.pi)).mpr (by linarith)⟩
  simp [centerComplex,h]

theorem centerComplex_at_seam (z:ℂ) (h:z.re=Real.pi):
    centerComplex z=z-2*(Real.pi:ℂ):=by
  have hi:centerIndex z.re=1:=by
    unfold centerIndex
    rw [h,show (Real.pi+Real.pi)/(2*Real.pi)=1 by field_simp [Real.pi_ne_zero];ring,Int.floor_one]
  simp [centerComplex,hi]

/-- Centered reduction is locally affine strictly inside its real
chart, even on a complex point. -/
theorem centerComplex_local_affine (z:ℂ) (hlo:-Real.pi<(centerComplex z).re)
    (hhi:(centerComplex z).re<Real.pi):
    centerComplex =ᶠ[𝓝 z] (fun w=>w-(centerIndex z.re:ℂ)*(2*(Real.pi:ℂ))) :=by
  let n:=centerIndex z.re
  let f(w:ℂ):ℂ:=w-(n:ℂ)*(2*(Real.pi:ℂ))
  have hf:Continuous f:=continuous_id.sub continuous_const
  have hc: f z=centerComplex z:=rfl
  have hOpen:IsOpen {w:ℂ| -Real.pi<(f w).re ∧ (f w).re<Real.pi}:=
    isOpen_Ioo.preimage (Complex.continuous_re.comp hf)
  have hn:{w:ℂ| -Real.pi<(f w).re ∧ (f w).re<Real.pi}∈𝓝 z:=
    hOpen.mem_nhds (by change -Real.pi<(f z).re ∧ (f z).re<Real.pi; rw [hc]; exact ⟨hlo,hhi⟩)
  filter_upwards [hn] with w hw
  have he:centerComplex (f w)=centerComplex w:=by
    unfold f
    simpa [sub_eq_add_neg,neg_mul] using centerComplex_period w (-n)
  rw [←he]
  exact centerComplex_eq _ (le_of_lt hw.1) hw.2

#print axioms XuGap.ActualNativeGlobalCenter.centerIndex_shift
#print axioms XuGap.ActualNativeGlobalCenter.centerComplex_period
#print axioms XuGap.ActualNativeGlobalCenter.globalApply_periodic
#print axioms XuGap.ActualNativeGlobalCenter.centerComplex_eq
#print axioms XuGap.ActualNativeGlobalCenter.centerComplex_at_seam
#print axioms XuGap.ActualNativeGlobalCenter.centerComplex_local_affine
end
end XuGap.ActualNativeGlobalCenter
