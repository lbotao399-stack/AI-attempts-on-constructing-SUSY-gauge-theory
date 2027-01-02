import OrbitTranslate
import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! # Translation difference quotients in the Schwartz topology -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace Paper.Occupied
open Filter LineDeriv
open scoped Topology SchwartzMap ContDiff
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem charge_second (u v : E) (f : 𝓢(E,ℂ)) (x : E) :
    ∂_{v} (∂_{u} f) x = fderiv ℝ (fderiv ℝ f) x v u := by
  have h : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (SchwartzMap.fderivCLM ℝ E ℂ f).differentiableAt
  have he : ⇑(∂_{u} f : 𝓢(E,ℂ)) = (ContinuousLinearMap.apply ℝ ℂ u) ∘ fderiv ℝ f := rfl
  rw [SchwartzMap.lineDerivOp_apply_eq_fderiv,he,
    ((ContinuousLinearMap.apply ℝ ℂ u).hasFDerivAt.comp x h.hasFDerivAt).fderiv]
  rfl

private theorem charge_commute (v : E) {j : ℕ} (u : Fin j → E) (f : 𝓢(E,ℂ)) :
    ∂_{v} (∂^{u} f) = ∂^{u} (∂_{v} f) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [iteratedLineDerivOp_succ_left,iteratedLineDerivOp_succ_left u (∂_{v} f),← ih]
    apply SchwartzMap.ext
    intro x
    rw [charge_second,charge_second]
    exact (((∂^{Fin.tail u} f : 𝓢(E,ℂ)).smooth 2).contDiffAt.isSymmSndFDerivAt (by simp)).eq _ _

private theorem charge_diff_jet (j : ℕ) (f : 𝓢(E,ℂ)) (x v : E) :
    fderiv ℝ (iteratedFDeriv ℝ j f) x v = iteratedFDeriv ℝ j (∂_{v} f : 𝓢(E,ℂ)) x := by
  apply ContinuousMultilinearMap.ext
  intro u
  have h := (f.smooth ⊤).differentiable_iteratedFDeriv (mod_cast ENat.coe_lt_top j) x
  rw [← fderiv_continuousMultilinear_apply_const_apply h]
  have he : (fun y => iteratedFDeriv ℝ j f y u) = ⇑(∂^{u} f : 𝓢(E,ℂ)) :=
    funext fun _ => SchwartzMap.iteratedLineDerivOp_eq_iteratedFDeriv.symm
  rw [he,← SchwartzMap.lineDerivOp_apply_eq_fderiv,charge_commute,
    SchwartzMap.iteratedLineDerivOp_eq_iteratedFDeriv]

private theorem charge_jet_sub (j : ℕ) (f g : 𝓢(E,ℂ)) (x : E) :
    iteratedFDeriv ℝ j (f-g : 𝓢(E,ℂ)) x =
      iteratedFDeriv ℝ j f x - iteratedFDeriv ℝ j g x :=
  iteratedFDeriv_sub_apply (f.smooth _).contDiffAt (g.smooth _).contDiffAt

private theorem charge_jet_translate (j : ℕ) (f : 𝓢(E,ℂ)) (x v : E) :
    iteratedFDeriv ℝ j (orbitTranslate v f) x = iteratedFDeriv ℝ j f (x+v) := by
  rw [show ⇑(orbitTranslate v f) = fun y => f (y+v) by exact funext (orbitTranslate_apply v f),
    iteratedFDeriv_comp_add_right]

private theorem charge_slope_zero (f : 𝓢(E,ℂ)) (v : E) :
    Tendsto (fun s : ℝ => s⁻¹ • (orbitTranslate (s • v) f - f)) (𝓝[≠] 0)
      (𝓝 (∂_{v} f : 𝓢(E,ℂ))) := by
  let g : 𝓢(E,ℂ) := ∂_{v} f
  have ht : Tendsto (fun s : ℝ => orbitTranslate (s • v) g) (𝓝 0) (𝓝 g) := by
    have h0 : orbitTranslate 0 g = g :=
      SchwartzMap.ext fun x => by rw [orbitTranslate_apply,add_zero]
    have hc : Continuous (fun s : ℝ => orbitTranslate (s • v) g) :=
      (orbitTranslate_continuous g).comp (continuous_id.smul continuous_const)
    simpa only [zero_smul,h0] using hc.tendsto (0:ℝ)
  apply ((schwartz_withSeminorms ℂ E ℂ).tendsto_nhds _ _).mpr
  rintro ⟨k,j⟩ ε hε
  have hδ := ((schwartz_withSeminorms ℂ E ℂ).tendsto_nhds _ _).mp ht
    (k,j) (ε/2) (half_pos hε)
  obtain ⟨δ,hδ',hball⟩ := Metric.mem_nhds_iff.mp hδ
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (0:ℝ) hδ')]
    with t ht0 ht'
  have htne : t ≠ 0 := ht0
  refine lt_of_le_of_lt (b:=ε/2) ?_ (half_lt_self hε)
  refine SchwartzMap.seminorm_le_bound ℂ k j _ (half_pos hε).le (fun x => ?_)
  let J := iteratedFDeriv ℝ j f
  let G := iteratedFDeriv ℝ j g
  let H (s : ℝ) := ‖x‖^k • (J (x+s • v) - s • G x)
  have hd (s : ℝ) : HasDerivAt H (‖x‖^k • (G (x+s • v) - G x)) s := by
    have hv : HasDerivAt (fun u : ℝ => x+u • v) v s := by
      simpa using ((hasDerivAt_id' s).smul_const v).const_add x
    have hdJ : DifferentiableAt ℝ J (x+s • v) :=
      (f.smooth ⊤).differentiable_iteratedFDeriv (mod_cast ENat.coe_lt_top j) _
    have hd' := hdJ.hasFDerivAt.comp_hasDerivAt s hv
    rw [show fderiv ℝ J (x+s • v) v = G (x+s • v) from charge_diff_jet j f _ v] at hd'
    have hg : HasDerivAt (fun u : ℝ => u • G x) (G x) s := by
      simpa using (hasDerivAt_id' s).smul_const (G x)
    exact (hd'.sub hg).const_smul (‖x‖^k)
  have hb (s : ℝ) (hs : s ∈ Metric.ball (0:ℝ) δ) : ‖deriv H s‖ ≤ ε/2 := by
    rw [(hd s).deriv,norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ ‖x‖^k)]
    have he := (SchwartzMap.le_seminorm ℂ k j (orbitTranslate (s • v) g - g) x).trans
      (le_of_lt (hball hs))
    rw [charge_jet_sub,charge_jet_translate] at he
    exact he
  have he := (convex_ball (0:ℝ) δ).norm_image_sub_le_of_norm_deriv_le
    (f:=H) (fun s _ => (hd s).differentiableAt) hb (Metric.mem_ball_self hδ') ht'
  rw [sub_zero] at he
  have he' : H t - H 0 = ‖x‖^k • t • (t⁻¹ • (J (x+t • v) - J x) - G x) := by
    unfold H
    rw [zero_smul,add_zero,zero_smul,sub_zero,← smul_sub,smul_sub t,smul_inv_smul₀ htne]
    congr 1
    abel
  rw [he',norm_smul,norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ ‖x‖^k),
    mul_comm ‖t‖,← mul_assoc] at he
  have hm : iteratedFDeriv ℝ j (t⁻¹ • (orbitTranslate (t • v) f - f) : 𝓢(E,ℂ)) x =
      t⁻¹ • iteratedFDeriv ℝ j (orbitTranslate (t • v) f - f : 𝓢(E,ℂ)) x :=
    iteratedFDeriv_const_smul_apply ((orbitTranslate (t • v) f - f).smooth _).contDiffAt
  change ‖x‖^k * ‖iteratedFDeriv ℝ j (t⁻¹ • (orbitTranslate (t • v) f - f) - g : 𝓢(E,ℂ)) x‖ ≤ _
  rw [charge_jet_sub,hm,charge_jet_sub,charge_jet_translate]
  exact le_of_mul_le_mul_right he (norm_pos_iff.mpr htne)

theorem charge_translate_slope (f : 𝓢(E,ℂ)) (v : E) (t : ℝ) :
    Tendsto (fun s : ℝ => s⁻¹ • (orbitTranslate ((t+s) • v) f - orbitTranslate (t • v) f))
      (𝓝[≠] 0) (𝓝 (orbitTranslate (t • v) (∂_{v} f))) := by
  let L := (orbitTranslate (t • v) : 𝓢(E,ℂ) →L[ℂ] 𝓢(E,ℂ)).restrictScalars ℝ
  refine ((L.continuous.tendsto _).comp (charge_slope_zero f v)).congr' (Eventually.of_forall ?_)
  intro s
  dsimp only [Function.comp_apply]
  rw [map_smul,map_sub,add_smul,← orbitTranslate_comp]
  rfl

end
end Paper.Occupied
