import CoreTaylor

/-! # Global smooth representative of the local log price

Raise the argument of the logarithm smoothly above a positive floor.
The modification leaves a neighbourhood of the identity unchanged.
Subtract the value and first derivative in the squared chord variable. -/

set_option autoImplicit false
noncomputable section
namespace Paper.Occupied
open Filter
open scoped ContDiff Topology Matrix.Norms.L2Operator

theorem price_extend {w : SU2 → ℝ} (hw : IsCutoff w) :
    ∃ (d δ : ℝ) (f : ℝ → ℝ), 0 < δ ∧ ContDiff ℝ ∞ f ∧ f 0 = 0 ∧
      _root_.deriv f 0 = 0 ∧ ∀ g : SU2, size g ^ 2 < δ →
        0 < w g ∧ f (size g ^ 2) =
          Real.log (w g) - Real.log (w 1) + d/2 * size g ^ 2 := by
  obtain ⟨k,hk,h⟩ := hw.smooth
  have h1 : w 1 = k 2 := by rw [h]; norm_num
  let u := fun s : ℝ => k (2-s)
  have hu : ContDiff ℝ ∞ u := hk.comp (contDiff_const.sub contDiff_id)
  have hu0 : u 0 = w 1 := by simpa only [u,sub_zero] using h1.symm
  let c := w 1 / 4
  have hc : 0 < c := div_pos hw.one (by norm_num)
  have h0 : c + c < u 0 := by rw [hu0]; unfold c; linarith only [hw.one]
  let v := fun s : ℝ =>
    c + Real.smoothTransition ((u s - c)/c) * (u s - c)
  have hv : ContDiff ℝ ∞ v := by
    have hsub : ContDiff ℝ ∞ (fun s => u s - c) := hu.sub contDiff_const
    exact contDiff_const.add (((Real.smoothTransition.contDiff (n:=⊤)).comp
      (hsub.div_const c)).mul hsub)
  have hp (s : ℝ) : 0 < v s := by
    by_cases hs : u s ≤ c
    · have hn := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hs) hc.le
      simpa only [v,Real.smoothTransition.zero_of_nonpos hn,zero_mul,add_zero] using hc
    · exact add_pos_of_pos_of_nonneg hc (mul_nonneg (Real.smoothTransition.nonneg _)
        (sub_nonneg.mpr (le_of_not_ge hs)))
  have he (s : ℝ) (hs : c + c < u s) : v s = u s := by
    have hcut : 1 ≤ (u s - c) / c := (le_div_iff₀ hc).mpr (by linarith only [hs])
    unfold v
    rw [Real.smoothTransition.one_of_one_le hcut,one_mul]
    ring
  obtain ⟨δ,hδ,hloc⟩ := Metric.mem_nhds_iff.mp
    ((hu.continuous.continuousAt (x:=0)).preimage_mem_nhds (lt_mem_nhds h0))
  let F := fun s => Real.log (v s)
  have hF : ContDiff ℝ ∞ F := hv.log fun s => (hp s).ne'
  let f := fun s : ℝ => F s - F 0 - _root_.deriv F 0 * s
  refine ⟨-2 * _root_.deriv F 0,δ,f,hδ,?_,?_,?_,?_⟩
  · exact (hF.sub contDiff_const).sub (contDiff_const.mul contDiff_id)
  · simp only [f,sub_self,mul_zero]
  · have hf := ((hF.differentiable (by simp)) 0).hasDerivAt
    have hd := ((hf.sub_const (F 0)).sub
      ((hasDerivAt_id' (0:ℝ)).const_mul (_root_.deriv F 0))).deriv
    rw [mul_one,sub_self] at hd
    exact hd
  · intro g hg
    have hin : size g ^ 2 ∈ Metric.ball (0:ℝ) δ := by
      rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg (sq_nonneg _)]
      exact hg
    have hs : c + c < u (size g ^ 2) := hloc hin
    have hu' : u (size g ^ 2) = w g := by
      unfold u
      rw [core_size,sub_sub_cancel,h]
    have hv' : v (size g ^ 2) = w g := (he _ hs).trans hu'
    refine ⟨by rw [← hv']; exact hp _,?_⟩
    have hgF : F (size g ^ 2) = Real.log (w g) := congrArg Real.log hv'
    have hzero : F 0 = Real.log (w 1) := congrArg Real.log ((he 0 h0).trans hu0)
    unfold f
    rw [hgF,hzero]
    ring

end Paper.Occupied
end
