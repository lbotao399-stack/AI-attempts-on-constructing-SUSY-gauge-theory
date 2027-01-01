import TargetReconstruction.Root.AlgebraBound

namespace TargetReconstruction.Algebra
open Complex MeasureTheory Filter Paper
open scoped Topology SchwartzMap InnerProductSpace ComplexConjugate
noncomputable section

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {T : Theory V}

open Scaling

/-- The translated test function along a line. -/
def shift (e : Space) (f : Test) (t : ℝ) : Test := tr (t • e) f

/-- Translation is continuous in the Schwartz topology. -/
theorem shift_cont (e : Space) (f : Test) : Continuous (shift e f) :=
  (continuous_translate f).comp (continuous_id.smul continuous_const)

/-- At zero the test function is unchanged. -/
@[simp] theorem shift_zero (e : Space) (f : Test) : shift e f 0 = f := by
  simp [shift,tr_zero]

/-- The directional derivative is a Schwartz function. -/
def grad (e : Space) (f : Test) : Test :=
  SchwartzMap.evalCLM ℝ Space ℂ e (SchwartzMap.fderivCLM ℝ Space ℂ f)

/-- Scalar test functionals commute with integration over oriented intervals. -/
theorem integrate (g : ℝ → Test) (hg : Continuous g) (a b : ℝ) :
    ∃ f : Test, (∀ x, f x = ∫ t in a..b, g t x) ∧
      ∀ l : Test →L[ℂ] ℂ, (∫ t in a..b, l (g t)) = l f := by
  have h (u v : ℝ) := exists_integral (μ := volume.restrict (Set.Ioc u v)) g hg
    (fun k m => (((schwartz_withSeminorms ℂ Space ℂ).continuous_seminorm (k,m)).comp hg).integrableOn_Icc.mono_set
      Set.Ioc_subset_Icc_self)
  obtain ⟨f,hf,lf⟩ := h a b
  obtain ⟨k,hk,lk⟩ := h b a
  exact ⟨f-k,fun x => by rw [sub_apply,hf,hk]; rfl,
    fun l => by rw [map_sub,← lf,← lk]; rfl⟩

/-- Differentiating a translation against a tempered functional gives the negative derivative. -/
theorem shift_deriv (l : Test →L[ℂ] ℂ) (e : Space) (f : Test) (t : ℝ) :
    HasDerivAt (fun s => l (shift e f s)) (-l (shift e (grad e f) t)) t := by
  let g := fun s => -shift e (grad e f) s
  have hg : Continuous g := (shift_cont _ _).neg
  have h (s : ℝ) : (∫ u in (0:ℝ)..s, l (g u)) = l (shift e f s) - l f := by
    obtain ⟨k,hk,hl⟩ := integrate g hg 0 s
    rw [hl,← map_sub]
    apply congrArg l
    ext x
    rw [hk,sub_apply]
    have hd (u : ℝ) : HasDerivAt (fun r : ℝ => f (x - r • e)) (g u x) u := by
      have h₁ := ((hasDerivAt_id' u).smul_const e).const_sub x
      rw [one_smul] at h₁
      have h₂ := f.differentiableAt.hasFDerivAt.comp_hasDerivAt u h₁
      rw [map_neg] at h₂
      exact h₂
    have hc : Continuous (fun u => g u x) := by
      change Continuous (fun u : ℝ => -grad e f (x - u • e))
      exact ((grad e f).continuous.comp (continuous_const.sub (continuous_id.smul continuous_const))).neg
    simpa only [zero_smul,sub_zero,shift,tr_apply] using intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u _ => hd u) (hc.intervalIntegrable 0 s)
  have hc : Continuous (fun u => l (g u)) := l.continuous.comp hg
  have d := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  have he : l (g t) = -l (shift e (grad e f) t) := map_neg _ _
  rw [he] at d
  exact (d.add_const (l f)).congr_of_eventuallyEq
    (.of_forall fun s => by simp only [h,sub_add_cancel])

/-- The field matrix element as a continuous functional in the test argument. -/
def test (W : Wightman o T) (v : V) (x y : T.domain) : Test →L[ℂ] ℂ where
  toFun f := ⟪(x:T.H), T.field v f y⟫_ℂ
  map_add' f g := by
    have h := W.linear v 1 f g y
    rw [one_smul,one_smul] at h
    rw [h,Submodule.coe_add,inner_add_right]
  map_smul' c f := by
    have h0 : T.field v 0 y = 0 := by simpa using W.linear v 1 0 0 y
    simpa [h0,inner_smul_right] using congrArg (fun z : T.domain => ⟪(x:T.H), (z:T.H)⟫_ℂ) (W.linear v c f 0 y)
  cont := W.tempered v x y

/-- Boundedness on the derivative path gives norm continuity for a translated field vector. -/
theorem field_cont (W : Wightman o T) (v : V) (y : T.domain) (e : Space) (f : Test) :
    Tendsto (fun t => (T.field v (shift e f t) y : T.H)) (𝓝 0) (𝓝 (T.field v f y : T.H)) := by
  let l := fun x : T.domain => (‖(x:T.H)‖ : ℂ)⁻¹ • test W v x y
  have hb (g : Test) : ∃ C, ∀ x, ‖l x g‖ ≤ C := by
    refine ⟨‖(T.field v g y : T.H)‖,fun x => ?_⟩
    change ‖(‖(x:T.H)‖ : ℂ)⁻¹ * ⟪(x:T.H), T.field v g y⟫_ℂ‖ ≤ _
    rw [norm_mul,norm_inv,norm_real,Real.norm_of_nonneg (norm_nonneg _)]
    rcases (norm_nonneg (x:T.H)).eq_or_lt with h|h
    · simp [← h]
    exact (inv_mul_le_iff₀ h).mpr (norm_inner_le_norm _ _)
  obtain ⟨C,hC⟩ := path_bound l hb _ (shift_cont e (grad e f))
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have ht : Tendsto (fun t : ℝ => C * ‖t - 0‖) (𝓝 0) (𝓝 0) :=
    Continuous.tendsto' (by fun_prop) _ _ (by simp)
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ ht
  filter_upwards [Icc_mem_nhds (show (-1:ℝ) < 0 by norm_num) zero_lt_one] with t ht'
  let x := T.field v (shift e f t) y - T.field v f y
  have hd := shift_deriv (l x) e f
  have hm := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun s _ => (hd s).differentiableAt)
    (fun s hs => by rw [(hd s).deriv,norm_neg]; exact hC s hs x)
    (convex_Icc (-1:ℝ) 1) (by simp : (0:ℝ) ∈ Set.Icc (-1:ℝ) 1) ht'
  rw [shift_zero] at hm
  refine le_trans (le_of_eq ?_) hm
  change ‖(x:T.H)‖ = ‖(‖(x:T.H)‖ : ℂ)⁻¹ * ⟪(x:T.H), T.field v (shift e f t) y⟫_ℂ -
    (‖(x:T.H)‖ : ℂ)⁻¹ * ⟪(x:T.H), T.field v f y⟫_ℂ‖
  rw [← mul_sub,← inner_sub_right]
  change ‖(x:T.H)‖ = ‖(‖(x:T.H)‖ : ℂ)⁻¹ * ⟪(x:T.H),(x:T.H)⟫_ℂ‖
  rw [inner_self_eq_norm_sq_to_K,norm_mul,norm_inv,norm_pow,RCLike.norm_ofReal,
    abs_of_nonneg (norm_nonneg _),norm_real,Real.norm_of_nonneg (norm_nonneg _)]
  rcases (norm_nonneg (x:T.H)).eq_or_lt with h|h
  · simp [← h]
  field_simp

end
end TargetReconstruction.Algebra
