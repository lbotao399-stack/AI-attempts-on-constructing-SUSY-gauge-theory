import XuGap.ActualU03Ray948
import Mathlib.Analysis.Complex.Liouville

/-! Actual directional Cauchy step used at every inverse coupling
correction (122.2), using the strict ray geometry and full original
correction holomorphy on the larger tail domain. -/
noncomputable section
namespace XuGap.ActualU03CauchyLine948
open Set Metric
open XuGap.ActualU03FixedTrajectory948 XuGap.ActualU03Ray948

theorem line_deriv_bound (f:ℂ→ℂ) (R C:ℝ) (hR:0<R)
    (hd:∀ t:ℝ,t∈Icc (0:ℝ) 1→DiffContOnCl ℂ f (ball (t:ℂ) R))
    (hv:∀ t:ℝ,t∈Icc (0:ℝ) 1→∀ z∈sphere (t:ℂ) R,‖f z‖≤C) :
    ‖f 1-f 0‖≤C/R := by
  let g:ℝ→ℂ:=fun t=>f (t:ℂ)
  have hder (t:ℝ) (ht:t∈Icc (0:ℝ) 1) :
      HasDerivWithinAt g (deriv f (t:ℂ)) (Icc (0:ℝ) 1) t :=
    ((hd t ht).differentiableAt isOpen_ball (mem_ball_self hR)).hasDerivAt.comp_ofReal.hasDerivWithinAt
  have hbound (t:ℝ) (ht:t∈Ico (0:ℝ) 1) :
      ‖deriv f (t:ℂ)‖≤C/R :=
    Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hR (hd t ⟨ht.1,ht.2.le⟩) (hv t ⟨ht.1,ht.2.le⟩)
  simpa [g] using norm_image_sub_le_of_norm_deriv_le_segment_01' hder hbound

def tailBox {N:ℕ} (j:ℕ) (c:Trial N) (r:Fin (N+1)→ℝ):Set (Trial N):=
  {b|∀ s:Fin (N+1),j<s.val→‖b s-c s‖<3*r s}

theorem actual_cauchy_tail {N:ℕ} (j:ℕ) (c:Trial N) (r:Fin (N+1)→ℝ)
    (b b':Trial N) (hb:b∈box c r) (hb':b'∈box c r)
    (Δ:Trial N→ℂ) (d R:ℝ) (_hd:0≤d) (hR:0<R)
    (hr:∀ s:Fin (N+1),j<s.val→R≤r s)
    (hΔ:∀ v∈tailBox j c r,‖Δ v‖≤d)
    (hDiff:∀ t:ℝ,t∈Icc (0:ℝ) 1→b'≠b→
      DiffContOnCl ℂ (fun z=>Δ (ray b b' z)) (ball (t:ℂ) (R/‖b'-b‖))) :
    ‖Δ b'-Δ b‖≤(d/R)*‖b'-b‖ := by
  by_cases hbb:b'=b
  · simp [hbb]
  let r' := R/‖b'-b‖
  have hn:0<‖b'-b‖:=norm_pos_iff.mpr (sub_ne_zero.mpr hbb)
  have hr':0<r':=div_pos hR hn
  let f:ℂ→ℂ:=fun z=>Δ (ray b b' z)
  have hbound (t:ℝ) (ht:t∈Icc (0:ℝ) 1) (z:ℂ) (hz:z∈sphere (t:ℂ) r') : ‖f z‖≤d := by
    apply hΔ
    intro s hs
    have he : (t:ℂ)+(z-(t:ℂ))=z := by ring
    rw [←he]
    have hzn : ‖z-(t:ℂ)‖=r' := by simpa [Metric.mem_sphere,dist_eq_norm] using hz
    apply ray_tail_inside c r b b' hb hb' t ht _ R s _ (hr s hs) (hR.trans_le (hr s hs))
    rw [hzn]
    exact (div_mul_cancel₀ _ hn.ne').le
  have h := line_deriv_bound f r' d hr' (fun t ht=>hDiff t ht hbb) hbound
  have e1:ray b b' 1=b':=by unfold ray; simp
  have e0:ray b b' 0=b:=by unfold ray; simp
  change ‖Δ (ray b b' 1)-Δ (ray b b' 0)‖≤d/r' at h
  rw [e1,e0] at h
  exact h.trans_eq (by unfold r'; rw [div_div_eq_mul_div,mul_div_right_comm])

end XuGap.ActualU03CauchyLine948
end
#print axioms XuGap.ActualU03CauchyLine948.line_deriv_bound
#print axioms XuGap.ActualU03CauchyLine948.actual_cauchy_tail
