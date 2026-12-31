import ActualRadialTaylorLite432

/-! Complete elementary radius-limit contacts once the actual
finite Wick sector is conserved. The curvature Taylor remainder
bound is not interpreted as an approximate Ward identity:
radius independence upgrades it to an exact local coefficient. -/
namespace ActualRadialTaylorLite432
open MeasureTheory Set Metric Filter
noncomputable section

theorem exact_of_small_error (a b : ℂ) (M : ℝ) (hM : 0≤M)
    (H : ∀ ε>0,‖a-b‖≤ε*M) : a=b := by
  by_contra h
  have hn : 0<‖a-b‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h)
  have he : 0<‖a-b‖/(2*(M+1)) := by positivity
  have hh := H _ he
  have ht := (le_div_iff₀ (by positivity : 0<2*(M+1))).mp (show
    ‖a-b‖ ≤ (‖a-b‖*M)/(2*(M+1)) from by simpa [mul_div_assoc,mul_comm] using hh)
  nlinarith

/-- Rescaled homogeneous double-local pattern is r^-4 times a
fixed coefficient. Exact local radius independence forces zero. -/
theorem double_local_flux_zero (C value : ℂ) (r0 : ℝ) (hr0 : 0<r0)
    (H : ∀ r>0,r<r0→value=C/(r:ℂ)^4) : value=0 := by
  have h1 := H (r0/2) (by positivity) (by linarith)
  have h2 := H (r0/4) (by positivity) (by linarith)
  have he : C=0 := by
    have hh := h1.symm.trans h2
    field_simp [Complex.ofReal_ne_zero.mpr hr0.ne'] at hh
    have hx : (r0:ℂ)^4≠0 := pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hr0.ne')
    have h := show C*(r0:ℂ)^4=0 from by linear_combination hh
    exact (mul_eq_zero.mp h).resolve_right hx
  rw [h1,he,zero_div]

/-- First-curvature residue. W is the actual fixed rescaled
angular coefficient (degree −4 contraction and test derivative);
its constant angular moment is zero. If the local flux equals
one value at every small radius, the first Taylor coefficient
is exactly that value, not merely asymptotically. -/
theorem curvature_local_exact
    {f:E4→ℂ} {x:E4} {D:E4→L[ℝ]ℂ} (hf:HasFDerivAt f D x)
    (W:E4→ℂ) (hW:Integrable W) (R r0:ℝ) (hR:0<R) (hr0:0<r0)
    (hs:∀ u:E4,W u≠0→‖u‖≤R)
    (hzero : (∫ u:E4,W u)=0)
    (hD : Integrable (fun u:E4=>W u*D u))
    (hF : ∀ r>0,r<r0→Integrable (fun u:E4=>W u*f (x+r•u)))
    (value:ℂ)
    (H:∀ r>0,r<r0→value=(∫ u:E4,W u*f (x+r•u))/(r:ℂ)) :
    value=∫ u:E4,W u*D u := by
  apply exact_of_small_error _ _ (R*(∫ u:E4,‖W u‖)) (by positivity)
  intro ε hε
  obtain ⟨δ,hδ,hest⟩ := weighted_taylor_error hf W hW R ε hR hε hs
  let r:=min δ r0/2
  have hr:0<r := by unfold r; positivity
  have hrδ:r<δ := by unfold r; linarith [min_le_left δ r0]
  have hrr0:r<r0 := by unfold r; linarith [min_le_right δ r0]
  have he : (∫ u:E4,W u*((f (x+r•u)-f x)/(r:ℂ)-D u))=
      value-(∫ u:E4,W u*D u) := by
    have hF' := hF r hr hrr0
    have hc : Integrable (fun u:E4=>W u*f x) := hW.mul_const _
    simp_rw [mul_sub,sub_div,mul_sub,mul_div_assoc]
    rw [integral_sub ((hF'.div_const _).sub (hc.div_const _)) hD,
      integral_sub (hF'.div_const _) (hc.div_const _),
      integral_div,integral_div,integral_mul_const,hzero,zero_mul,zero_div,sub_zero,
      ←H r hr hrr0]
  have hh:=hest r hr hrδ
  rw [he] at hh
  simpa [mul_assoc] using hh

end
end ActualRadialTaylorLite432

#print axioms ActualRadialTaylorLite432.double_local_flux_zero
#print axioms ActualRadialTaylorLite432.curvature_local_exact

namespace ActualRadialTaylorLite432
open MeasureTheory Set Metric Filter
noncomputable section

theorem local_continuity_uniform {f:E4→ℂ} {x:E4} (hf:ContinuousAt f x)
    (R ε:ℝ) (hR:0<R) (hε:0<ε) :
    ∃ δ>0,∀ r>0,r<δ→∀ u:E4,‖u‖≤R→‖f (x+r•u)-f x‖≤ε := by
  have h : ∀ᶠ y in 𝓝 x, ‖f y-f x‖<ε :=
    hf.eventually (Metric.ball_mem_nhds _ hε)
  obtain ⟨d,hd,hdest⟩ := Metric.mem_nhds_iff.mp h
  refine ⟨d/(R+1),by positivity,?_⟩
  intro r hr hrs u hu
  have hdist : dist (x+r•u) x<d := by
    rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos hr]
    have ht := (lt_div_iff₀ (by positivity : 0<R+1)).mp hrs
    calc
      _ ≤ r*R := mul_le_mul_of_nonneg_left hu hr.le
      _ < d := by linarith
  exact (hdest (Metric.mem_ball.mpr hdist)).le

/-- Single spinor contact has no residual positive or negative r
power after rescaling. Uniform continuity of the exterior
contraction coefficient and radius independence give exact
constant-angle residue. -/
theorem spinor_local_exact {f:E4→ℂ} {x:E4} (hf:ContinuousAt f x)
    (W:E4→ℂ) (hW:Integrable W) (R r0:ℝ) (hR:0<R) (hr0:0<r0)
    (hs:∀ u:E4,W u≠0→‖u‖≤R)
    (hF:∀ r>0,r<r0→Integrable (fun u:E4=>W u*f (x+r•u)))
    (value:ℂ)
    (H:∀ r>0,r<r0→value=∫ u:E4,W u*f (x+r•u)) :
    value=(∫ u:E4,W u)*f x := by
  apply exact_of_small_error _ _ (∫ u:E4,‖W u‖) (by positivity)
  intro ε hε
  obtain ⟨δ,hδ,hest⟩ := local_continuity_uniform hf R ε hR hε
  let r:=min δ r0/2
  have hr:0<r := by unfold r; positivity
  have hrδ:r<δ := by unfold r; linarith [min_le_left δ r0]
  have hrr0:r<r0 := by unfold r; linarith [min_le_right δ r0]
  rw [H r hr hrr0,←integral_mul_const,←integral_sub (hF r hr hrr0) (hW.mul_const _)]
  simp_rw [←mul_sub]
  have hi : Integrable (fun u:E4=>ε*‖W u‖) := hW.norm.const_mul ε
  calc
    _ ≤ ∫ u:E4,ε*‖W u‖ := by
      apply norm_integral_le_of_norm_le hi
      filter_upwards [] with u
      by_cases hu:W u=0
      · simp [hu]
      rw [norm_mul,mul_comm ε]
      exact mul_le_mul_of_nonneg_left (hest r hr hrδ u (hs u hu)) (norm_nonneg _)
    _ = _ := integral_const_mul _ _

/-- No-local-contraction term has positive radial scale r³.
A bounded rescaled coefficient and exact radius independence
force zero. -/
theorem no_local_flux_zero (value:ℂ) (B r0:ℝ) (hB:0≤B) (hr0:0<r0)
    (H:∀ r>0,r<r0→‖value‖≤r^3*B) : value=0 := by
  by_contra hv
  have hn:0<‖value‖ := norm_pos_iff.mpr hv
  let r:=min (min (r0/2) 1) (‖value‖/(2*(B+1)))
  have hr:0<r := by unfold r; positivity
  have hr0':r<r0 := by have h:=min_le_left (min (r0/2) 1) (‖value‖/(2*(B+1)))
                          have h' := min_le_left (r0/2) (1:ℝ)
                          unfold r; linarith
  have hr1:r≤1 := (min_le_left _ _).trans (min_le_right _ _)
  have hrn:r≤‖value‖/(2*(B+1)) := min_le_right _ _
  have hh := H r hr hr0'
  have hp : r^3≤r := by nlinarith [mul_nonneg hr.le (mul_nonneg hr.le (sub_nonneg.mpr hr1))]
  have hle := mul_le_mul_of_nonneg_right hp hB
  have h := (le_div_iff₀ (by positivity : 0<2*(B+1))).mp hrn
  nlinarith

end
end ActualRadialTaylorLite432

#print axioms ActualRadialTaylorLite432.spinor_local_exact
#print axioms ActualRadialTaylorLite432.no_local_flux_zero
