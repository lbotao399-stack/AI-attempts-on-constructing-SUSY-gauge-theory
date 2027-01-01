import TargetProductAtlas.SupportSpace

/-!
# Schwartz-topology convergence of finite-difference quotients

For any real normed space `E`, direction `e : E`, and Schwartz test
function `f : 𝓢(E, ℂ)`, proves quantitative `O(|t|)` convergence in every Schwartz
seminorm of both the backward difference quotient `(f(x - t•e) - f(x)) / t` (matching
`OneSite.Difference`) and the central difference quotient
`(f(x - t•e) - f(x + t•e)) / (2t)` to `-∂_e f` as `t → 0` (`t ≠ 0`), together with
support containment and convergence in finite seminorm suprema.
-/

namespace TargetExactClauses
open Filter Topology Set MeasureTheory Complex
open TargetReconstruction TargetReconstruction.UniformOrder
open scoped SchwartzMap ContDiff
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ## Directional derivative and finite-difference quotients on `𝓢(E, ℂ)` -/

/-- Directional derivative `x ↦ fderiv ℝ f x e` as a Schwartz function. -/
def partialDeriv (e : E) (f : 𝓢(E, ℂ)) : 𝓢(E, ℂ) :=
  SchwartzMap.evalCLM ℂ E ℂ e (SchwartzMap.fderivCLM ℂ E ℂ f)

/-- Backward difference quotient `x ↦ t⁻¹ * (f (x - t • e) - f x)` on `𝓢(E, ℂ)`. -/
def backwardDiffQuot (e : E) (t : ℝ) (f : 𝓢(E, ℂ)) : 𝓢(E, ℂ) :=
  ((t⁻¹ : ℝ) : ℂ) • (SchwartzMap.compSubConstCLM ℂ (t • e) f - f)

/-- Central difference quotient `x ↦ (2t)⁻¹ * (f (x - t • e) - f (x + t • e))` on `𝓢(E, ℂ)`. -/
def centralDiffQuot (e : E) (t : ℝ) (f : 𝓢(E, ℂ)) : 𝓢(E, ℂ) :=
  (((2 * t)⁻¹ : ℝ) : ℂ) •
    (SchwartzMap.compSubConstCLM ℂ (t • e) f - SchwartzMap.compSubConstCLM ℂ (-(t • e)) f)

theorem partialDeriv_apply (e : E) (f : 𝓢(E, ℂ)) (x : E) :
    partialDeriv e f x = fderiv ℝ f x e := rfl

theorem backwardDiffQuot_apply (e : E) (t : ℝ) (f : 𝓢(E, ℂ)) (x : E) :
    backwardDiffQuot e t f x = ((t⁻¹ : ℝ) : ℂ) * (f (x - t • e) - f x) := by
  simp [backwardDiffQuot, SchwartzMap.compSubConstCLM_apply]

theorem centralDiffQuot_apply (e : E) (t : ℝ) (f : 𝓢(E, ℂ)) (x : E) :
    centralDiffQuot e t f x = (((2 * t)⁻¹ : ℝ) : ℂ) * (f (x - t • e) - f (x + t • e)) := by
  simp [centralDiffQuot, SchwartzMap.compSubConstCLM_apply, sub_neg_eq_add]

theorem centralDiffQuot_eq_average (e : E) {t : ℝ} (ht : t ≠ 0) (f : 𝓢(E, ℂ)) :
    centralDiffQuot e t f = ((2 : ℂ)⁻¹) • (backwardDiffQuot e t f + backwardDiffQuot e (-t) f) := by
  ext x
  simp only [centralDiffQuot_apply, backwardDiffQuot_apply, smul_apply, add_apply, smul_eq_mul,
    neg_smul, sub_neg_eq_add, inv_neg, Complex.ofReal_neg, Complex.ofReal_inv, Complex.ofReal_mul,
    Complex.ofReal_ofNat]
  have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
  field_simp [htC]
  ring

/-! ## Support containment -/

theorem tsupport_compSubConstCLM_subset (v : E) (f : 𝓢(E, ℂ)) :
    tsupport (SchwartzMap.compSubConstCLM ℂ v f : E → ℂ) ⊆ (fun x => x + v) '' tsupport (f : E → ℂ) := by
  have heq : (SchwartzMap.compSubConstCLM ℂ v f : E → ℂ) = fun x => f (x - v) := by
    funext x
    simp [SchwartzMap.compSubConstCLM_apply]
  have hpre : tsupport (fun x : E => f (x - v)) ⊆ (fun x : E => x - v) ⁻¹' tsupport (f : E → ℂ) :=
    tsupport_comp_subset_preimage (f : E → ℂ) (continuous_id.sub continuous_const)
  intro x hx
  rw [heq] at hx
  exact ⟨x - v, hpre hx, sub_add_cancel x v⟩

theorem tsupport_partialDeriv_subset (e : E) (f : 𝓢(E, ℂ)) :
    tsupport (partialDeriv e f : E → ℂ) ⊆ tsupport (f : E → ℂ) := by
  refine closure_minimal ?_ (isClosed_tsupport _)
  intro x hx
  by_contra hnot
  have hnhds : (tsupport (f : E → ℂ))ᶜ ∈ 𝓝 x := (isClosed_tsupport _).isOpen_compl.mem_nhds hnot
  have hev : (f : E → ℂ) =ᶠ[𝓝 x] Function.const E (0 : ℂ) := by
    filter_upwards [hnhds] with y hy
    exact image_eq_zero_of_notMem_tsupport hy
  have hd : fderiv ℝ (f : E → ℂ) x = 0 := by
    rw [hev.fderiv_eq, fderiv_const]
    rfl
  exact hx (by simp [partialDeriv_apply, hd])

theorem tsupport_backwardDiffQuot_subset {K : Set E} (e : E) (t : ℝ)
    (f : 𝓢(E, ℂ)) (hf : tsupport (f : E → ℂ) ⊆ K)
    (hshift : ∀ y ∈ tsupport (f : E → ℂ), y + t • e ∈ K) :
    tsupport (backwardDiffQuot e t f : E → ℂ) ⊆ K := by
  refine (tsupport_smul_subset_right (fun _ : E => ((t⁻¹ : ℝ) : ℂ)) _).trans ?_
  refine (tsupport_sub (SchwartzMap.compSubConstCLM ℂ (t • e) f : E → ℂ) (f : E → ℂ)).trans ?_
  refine union_subset ?_ hf
  refine (tsupport_compSubConstCLM_subset (t • e) f).trans ?_
  rintro _ ⟨y, hy, rfl⟩
  exact hshift y hy

theorem tsupport_centralDiffQuot_subset {K : Set E} (e : E) (t : ℝ)
    (f : 𝓢(E, ℂ))
    (hpos : ∀ y ∈ tsupport (f : E → ℂ), y + t • e ∈ K)
    (hneg : ∀ y ∈ tsupport (f : E → ℂ), y - t • e ∈ K) :
    tsupport (centralDiffQuot e t f : E → ℂ) ⊆ K := by
  refine (tsupport_smul_subset_right (fun _ : E => (((2 * t)⁻¹ : ℝ) : ℂ)) _).trans ?_
  refine (tsupport_sub _ _).trans (union_subset ?_ ?_)
  · refine (tsupport_compSubConstCLM_subset (t • e) f).trans ?_
    rintro _ ⟨y, hy, rfl⟩
    exact hpos y hy
  · refine (tsupport_compSubConstCLM_subset (-(t • e)) f).trans ?_
    rintro _ ⟨y, hy, rfl⟩
    simpa [sub_eq_add_neg] using hneg y hy

/-! ## Commutation of `iteratedFDeriv` with translation and directional derivative -/

theorem iteratedFDeriv_compSubConst (q : ℕ) (v : E) (f : 𝓢(E, ℂ)) (x : E) :
    iteratedFDeriv ℝ q (SchwartzMap.compSubConstCLM ℂ v f : E → ℂ) x =
      iteratedFDeriv ℝ q (f : E → ℂ) (x - v) := by
  induction q generalizing x with
  | zero =>
    ext m
    simp [iteratedFDeriv_zero_apply, SchwartzMap.compSubConstCLM_apply]
  | succ q ih =>
    have hfun : iteratedFDeriv ℝ q (SchwartzMap.compSubConstCLM ℂ v f : E → ℂ) =
        fun y => iteratedFDeriv ℝ q (f : E → ℂ) (y - v) := funext ih
    ext m
    rw [iteratedFDeriv_succ_apply_left, iteratedFDeriv_succ_apply_left, hfun, fderiv_comp_sub]

theorem iteratedFDeriv_partialDeriv (q : ℕ) (e : E) (f : 𝓢(E, ℂ)) (x : E) :
    iteratedFDeriv ℝ q (partialDeriv e f : E → ℂ) x =
      fderiv ℝ (iteratedFDeriv ℝ q (f : E → ℂ)) x e := by
  induction q generalizing x with
  | zero =>
    have h0 : iteratedFDeriv ℝ 0 (f : E → ℂ) =
        (continuousMultilinearCurryFin0 ℝ E ℂ).symm ∘ (f : E → ℂ) := by
      ext y m
      simp [iteratedFDeriv_zero_apply]
    have hd : HasFDerivAt (iteratedFDeriv ℝ 0 (f : E → ℂ))
        ((continuousMultilinearCurryFin0 ℝ E ℂ).symm.toContinuousLinearMap.comp (fderiv ℝ (f : E → ℂ) x)) x := by
      rw [h0]
      exact (continuousMultilinearCurryFin0 ℝ E ℂ).symm.toContinuousLinearMap.hasFDerivAt.comp x
        (((f.smooth 1).differentiable one_ne_zero x).hasFDerivAt)
    ext m
    rw [hd.fderiv]
    simp [iteratedFDeriv_zero_apply, partialDeriv_apply]
  | succ q ih =>
    have hfun : iteratedFDeriv ℝ q (partialDeriv e f : E → ℂ) =
        fun y => fderiv ℝ (iteratedFDeriv ℝ q (f : E → ℂ)) y e := funext ih
    set g : E → (E [×q]→L[ℝ] ℂ) := iteratedFDeriv ℝ q (f : E → ℂ)
    have hg_smooth : ContDiff ℝ (2 : ℕ∞) g := by
      have hf' : ContDiff ℝ ((2 : ℕ∞) + (q : ℕ∞)) (f : E → ℂ) := f.smooth (2 + q)
      exact hf'.iteratedFDeriv_right le_rfl
    have hg_fderiv_diff : DifferentiableAt ℝ (fderiv ℝ g) x := by
      have h1 : ContDiff ℝ (1 : ℕ∞) (fderiv ℝ g) :=
        hg_smooth.fderiv_right (show ((1 : ℕ∞) : WithTop ℕ∞) + 1 ≤ (2 : ℕ∞) by norm_num)
      exact h1.differentiable one_ne_zero x
    have hsymm : IsSymmSndFDerivAt ℝ g x :=
      hg_smooth.contDiffAt.isSymmSndFDerivAt (by simp)
    have hd_lhs : HasFDerivAt (fun y => fderiv ℝ g y e)
        ((ContinuousLinearMap.apply ℝ (E [×q]→L[ℝ] ℂ) e).comp (fderiv ℝ (fderiv ℝ g) x)) x :=
      (ContinuousLinearMap.apply ℝ (E [×q]→L[ℝ] ℂ) e).hasFDerivAt.comp x hg_fderiv_diff.hasFDerivAt
    have h_lhs : fderiv ℝ (fun y => fderiv ℝ g y e) x =
        (ContinuousLinearMap.apply ℝ (E [×q]→L[ℝ] ℂ) e).comp (fderiv ℝ (fderiv ℝ g) x) :=
      hd_lhs.fderiv
    let curryCLM : (E →L[ℝ] E [×q]→L[ℝ] ℂ) →L[ℝ] E [×q + 1]→L[ℝ] ℂ :=
      (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (q + 1) => E) ℂ).symm.toLinearIsometry.toContinuousLinearMap
    have h_rhs : fderiv ℝ (iteratedFDeriv ℝ (q + 1) (f : E → ℂ)) x =
        curryCLM.comp (fderiv ℝ (fderiv ℝ g) x) := by
      have hsucc : iteratedFDeriv ℝ (q + 1) (f : E → ℂ) = curryCLM ∘ fderiv ℝ g :=
        iteratedFDeriv_succ_eq_comp_left
      rw [hsucc]
      exact (curryCLM.hasFDerivAt.comp x hg_fderiv_diff.hasFDerivAt).fderiv
    ext m
    rw [iteratedFDeriv_succ_apply_left, hfun, h_lhs, h_rhs]
    exact congrArg (fun L => L (Fin.tail m)) (hsymm.eq (m 0) e)

/-! ## Quantitative `O(|t|)` Schwartz seminorm convergence -/

private lemma hasDerivAt_iteratedFDeriv_sub_smul (q : ℕ) (e : E) (f : 𝓢(E, ℂ)) (x : E) (c : ℝ)
    (s : ℝ) :
    HasDerivAt (fun r : ℝ => iteratedFDeriv ℝ q (f : E → ℂ) (x - (r * c) • e))
      ((-c) • iteratedFDeriv ℝ q (partialDeriv e f : E → ℂ) (x - (s * c) • e)) s := by
  have hg_smooth : ContDiff ℝ (1 : ℕ∞) (iteratedFDeriv ℝ q (f : E → ℂ)) :=
    (f.smooth (1 + q)).iteratedFDeriv_right le_rfl
  have hg : DifferentiableAt ℝ (iteratedFDeriv ℝ q (f : E → ℂ)) (x - (s * c) • e) :=
    hg_smooth.differentiable one_ne_zero _
  have hline : HasDerivAt (fun r : ℝ => x - (r * c) • e) ((-c) • e) s := by
    have h1 : HasDerivAt (fun r : ℝ => r * c) c s := by
      simpa using (hasDerivAt_id s).mul_const c
    have h2 : HasDerivAt (fun r : ℝ => (r * c) • e) (c • e) s := h1.smul_const e
    simpa [neg_smul] using h2.const_sub x
  have hcomp := hg.hasFDerivAt.comp_hasDerivAt s hline
  rw [map_smul, ← iteratedFDeriv_partialDeriv q e f (x - (s * c) • e)] at hcomp
  exact hcomp

private lemma iteratedFDeriv_backwardDiffQuot_add_partialDeriv (q : ℕ) (e : E) {t : ℝ} (ht : t ≠ 0)
    (f : 𝓢(E, ℂ)) (x : E) :
    iteratedFDeriv ℝ q ((backwardDiffQuot e t f + partialDeriv e f : 𝓢(E, ℂ)) : E → ℂ) x =
      t • ∫ s in (0 : ℝ)..1,
        s • ∫ u in (0 : ℝ)..1,
          iteratedFDeriv ℝ q (partialDeriv e (partialDeriv e f) : E → ℂ)
            (x - (u * (s * t)) • e) := by
  have hlin : iteratedFDeriv ℝ q ((backwardDiffQuot e t f + partialDeriv e f : 𝓢(E, ℂ)) : E → ℂ) x =
      t⁻¹ • (iteratedFDeriv ℝ q (f : E → ℂ) (x - t • e) - iteratedFDeriv ℝ q (f : E → ℂ) x) +
        iteratedFDeriv ℝ q (partialDeriv e f : E → ℂ) x := by
    have hadd : ((backwardDiffQuot e t f + partialDeriv e f : 𝓢(E, ℂ)) : E → ℂ) =
        ((backwardDiffQuot e t f : 𝓢(E, ℂ)) : E → ℂ) + (partialDeriv e f : E → ℂ) := rfl
    have hsmul : ((backwardDiffQuot e t f : 𝓢(E, ℂ)) : E → ℂ) =
        t⁻¹ • ((SchwartzMap.compSubConstCLM ℂ (t • e) f : E → ℂ) - (f : E → ℂ)) := by
      funext y
      simp [backwardDiffQuot, Complex.real_smul, SchwartzMap.compSubConstCLM_apply]
    have hf1 : ContDiffAt ℝ q (SchwartzMap.compSubConstCLM ℂ (t • e) f : E → ℂ) x :=
      ((SchwartzMap.compSubConstCLM ℂ (t • e) f).smooth q).contDiffAt
    have hf2 : ContDiffAt ℝ q (f : E → ℂ) x := (f.smooth q).contDiffAt
    have hf3 : ContDiffAt ℝ q (partialDeriv e f : E → ℂ) x :=
      ((partialDeriv e f).smooth q).contDiffAt
    have hsmul_it :
        iteratedFDeriv ℝ q (t⁻¹ • ((SchwartzMap.compSubConstCLM ℂ (t • e) f : E → ℂ) - (f : E → ℂ))) x =
          t⁻¹ • iteratedFDeriv ℝ q ((SchwartzMap.compSubConstCLM ℂ (t • e) f : E → ℂ) - (f : E → ℂ)) x :=
      iteratedFDeriv_const_smul_apply (hf1.sub hf2)
    rw [hadd, iteratedFDeriv_add_apply ((backwardDiffQuot e t f).smooth q).contDiffAt hf3,
      hsmul, hsmul_it, iteratedFDeriv_sub_apply hf1 hf2, iteratedFDeriv_compSubConst]
  rw [hlin]
  set h1 : E → (E [×q]→L[ℝ] ℂ) := iteratedFDeriv ℝ q (partialDeriv e f : E → ℂ)
  set h2 : E → (E [×q]→L[ℝ] ℂ) := iteratedFDeriv ℝ q (partialDeriv e (partialDeriv e f) : E → ℂ)
  have hc1 : Continuous h1 := ((partialDeriv e f).smooth q).continuous_iteratedFDeriv le_rfl
  have hc2 : Continuous h2 :=
    ((partialDeriv e (partialDeriv e f)).smooth q).continuous_iteratedFDeriv le_rfl
  have hcont1 : Continuous (fun s : ℝ => h1 (x - (s * t) • e)) :=
    hc1.comp (continuous_const.sub ((continuous_id.mul continuous_const).smul continuous_const))
  have hftc1 :
      ∫ s in (0 : ℝ)..1, (-t) • h1 (x - (s * t) • e) =
        iteratedFDeriv ℝ q (f : E → ℂ) (x - t • e) - iteratedFDeriv ℝ q (f : E → ℂ) x := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 1)
      (fun s _ => hasDerivAt_iteratedFDeriv_sub_smul q e f x t s)
      ((hcont1.const_smul (-t)).intervalIntegrable 0 1)
    rw [one_mul, zero_mul, zero_smul, sub_zero] at h
    exact h
  have hstep1 :
      t⁻¹ • (iteratedFDeriv ℝ q (f : E → ℂ) (x - t • e) - iteratedFDeriv ℝ q (f : E → ℂ) x) + h1 x =
        ∫ s in (0 : ℝ)..1, (h1 x - h1 (x - (s * t) • e)) := by
    rw [← hftc1, intervalIntegral.integral_smul, smul_smul, mul_neg, inv_mul_cancel₀ ht, neg_one_smul]
    have hconst : h1 x = ∫ _s in (0 : ℝ)..1, h1 x := by simp
    rw [neg_add_eq_sub]
    conv_lhs => lhs; rw [hconst]
    exact (intervalIntegral.integral_sub
      (continuous_const.intervalIntegrable 0 1)
      (hcont1.intervalIntegrable 0 1)).symm
  rw [hstep1]
  have hstep2 : ∀ s : ℝ,
      h1 x - h1 (x - (s * t) • e) =
        t • (s • ∫ u in (0 : ℝ)..1, h2 (x - (u * (s * t)) • e)) := by
    intro s
    have hcont2 : Continuous (fun u : ℝ => h2 (x - (u * (s * t)) • e)) :=
      hc2.comp (continuous_const.sub ((continuous_id.mul continuous_const).smul continuous_const))
    have hftc2 :
        ∫ u in (0 : ℝ)..1, (-(s * t)) • h2 (x - (u * (s * t)) • e) =
          h1 (x - (s * t) • e) - h1 x := by
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 1)
        (fun u _ => hasDerivAt_iteratedFDeriv_sub_smul q e (partialDeriv e f) x (s * t) u)
        ((hcont2.const_smul (-(s * t))).intervalIntegrable 0 1)
      rw [one_mul, zero_mul, zero_smul, sub_zero] at h
      exact h
    rw [intervalIntegral.integral_smul] at hftc2
    have hneg : h1 x - h1 (x - (s * t) • e) = -(h1 (x - (s * t) • e) - h1 x) := (neg_sub _ _).symm
    rw [hneg, ← hftc2, neg_smul, neg_neg, smul_smul, mul_comm]
  simp_rw [hstep2]
  rw [intervalIntegral.integral_smul]

theorem backwardDiffQuot_seminorm_bound (e : E) (f : 𝓢(E, ℂ)) (p q : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, t ≠ 0 → |t| ≤ 1 →
      SchwartzMap.seminorm ℂ p q (backwardDiffQuot e t f - (-partialDeriv e f)) ≤ C * |t| := by
  let f2 : 𝓢(E, ℂ) := partialDeriv e (partialDeriv e f)
  let M : ℝ := (2 : ℝ) ^ p * (SchwartzMap.seminorm ℂ p q f2 + ‖e‖ ^ p * SchwartzMap.seminorm ℂ 0 q f2)
  have hM : 0 ≤ M := by
    dsimp [M]
    positivity
  refine ⟨M, hM, fun t ht ht1 => ?_⟩
  rw [sub_neg_eq_add]
  refine SchwartzMap.seminorm_le_bound ℂ p q _ (mul_nonneg hM (abs_nonneg t)) fun x => ?_
  by_cases hxp0 : ‖x‖ ^ p = 0
  · rw [hxp0, zero_mul]
    exact mul_nonneg hM (abs_nonneg t)
  have hxp : 0 < ‖x‖ ^ p := lt_of_le_of_ne (pow_nonneg (norm_nonneg x) p) (Ne.symm hxp0)
  rw [iteratedFDeriv_backwardDiffQuot_add_partialDeriv q e ht f x, norm_smul, Real.norm_eq_abs]
  have houter :
      ‖∫ s in (0 : ℝ)..1, s • ∫ u in (0 : ℝ)..1,
          iteratedFDeriv ℝ q (f2 : E → ℂ) (x - (u * (s * t)) • e)‖ ≤ M / ‖x‖ ^ p := by
    have hbd :
        ‖∫ s in (0 : ℝ)..1, s • ∫ u in (0 : ℝ)..1,
            iteratedFDeriv ℝ q (f2 : E → ℂ) (x - (u * (s * t)) • e)‖ ≤
          (M / ‖x‖ ^ p) * |(1 : ℝ) - 0| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
        (C := M / ‖x‖ ^ p) fun s hs => ?_
      have hs01 : s ∈ Icc (0 : ℝ) 1 := by
        rw [uIoc_of_le zero_le_one] at hs
        exact ⟨hs.1.le, hs.2⟩
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs01.1]
      have hle1 : s * ‖∫ u in (0 : ℝ)..1, iteratedFDeriv ℝ q (f2 : E → ℂ) (x - (u * (s * t)) • e)‖ ≤
          ‖∫ u in (0 : ℝ)..1, iteratedFDeriv ℝ q (f2 : E → ℂ) (x - (u * (s * t)) • e)‖ :=
        mul_le_of_le_one_left (norm_nonneg _) hs01.2
      refine hle1.trans ?_
      have hinner :
          ‖∫ u in (0 : ℝ)..1, iteratedFDeriv ℝ q (f2 : E → ℂ) (x - (u * (s * t)) • e)‖ ≤
            (M / ‖x‖ ^ p) * |(1 : ℝ) - 0| := by
        refine intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
          (C := M / ‖x‖ ^ p) fun u hu => ?_
        rw [le_div_iff₀' hxp]
        have hu01 : u ∈ Icc (0 : ℝ) 1 := by
          rw [uIoc_of_le zero_le_one] at hu
          exact ⟨hu.1.le, hu.2⟩
        set y : E := x - (u * (s * t)) • e
        have hust : |u * (s * t)| ≤ 1 := by
          rw [abs_mul, abs_mul, abs_of_nonneg hu01.1, abs_of_nonneg hs01.1]
          exact mul_le_one₀ hu01.2 (mul_nonneg hs01.1 (abs_nonneg t))
            (mul_le_one₀ hs01.2 (abs_nonneg t) ht1)
        have hshift : ‖(u * (s * t)) • e‖ ≤ ‖e‖ := by
          rw [norm_smul, Real.norm_eq_abs]
          exact (mul_le_mul_of_nonneg_right hust (norm_nonneg e)).trans_eq (one_mul _)
        have htri : ‖x‖ ≤ ‖y‖ + ‖e‖ := by
          have hx : x = y + (u * (s * t)) • e := by simp [y]
          calc ‖x‖ = ‖y + (u * (s * t)) • e‖ := by rw [hx]
            _ ≤ ‖y‖ + ‖(u * (s * t)) • e‖ := norm_add_le _ _
            _ ≤ ‖y‖ + ‖e‖ := by gcongr
        have hpow : ‖x‖ ^ p ≤ (2 : ℝ) ^ p * (‖y‖ ^ p + ‖e‖ ^ p) := by
          have h2 : ‖y‖ + ‖e‖ ≤ 2 * max ‖y‖ ‖e‖ := by
            linarith [le_max_left ‖y‖ ‖e‖, le_max_right ‖y‖ ‖e‖]
          have hm : (max ‖y‖ ‖e‖) ^ p ≤ ‖y‖ ^ p + ‖e‖ ^ p := by
            rcases le_total ‖y‖ ‖e‖ with hle | hle
            · rw [max_eq_right hle]; linarith [pow_nonneg (norm_nonneg y) p]
            · rw [max_eq_left hle]; linarith [pow_nonneg (norm_nonneg e) p]
          calc ‖x‖ ^ p ≤ (‖y‖ + ‖e‖) ^ p := pow_le_pow_left₀ (norm_nonneg x) htri p
            _ ≤ (2 * max ‖y‖ ‖e‖) ^ p := pow_le_pow_left₀ (by positivity) h2 p
            _ = (2 : ℝ) ^ p * (max ‖y‖ ‖e‖) ^ p := mul_pow _ _ _
            _ ≤ (2 : ℝ) ^ p * (‖y‖ ^ p + ‖e‖ ^ p) := mul_le_mul_of_nonneg_left hm (by positivity)
        have hsp : ‖y‖ ^ p * ‖iteratedFDeriv ℝ q (f2 : E → ℂ) y‖ ≤ SchwartzMap.seminorm ℂ p q f2 :=
          SchwartzMap.le_seminorm ℂ p q f2 y
        have hs0 : ‖iteratedFDeriv ℝ q (f2 : E → ℂ) y‖ ≤ SchwartzMap.seminorm ℂ 0 q f2 := by
          simpa using SchwartzMap.le_seminorm ℂ 0 q f2 y
        calc ‖x‖ ^ p * ‖iteratedFDeriv ℝ q (f2 : E → ℂ) y‖
            ≤ (2 : ℝ) ^ p * (‖y‖ ^ p + ‖e‖ ^ p) * ‖iteratedFDeriv ℝ q (f2 : E → ℂ) y‖ :=
              mul_le_mul_of_nonneg_right hpow (norm_nonneg _)
          _ = (2 : ℝ) ^ p * (‖y‖ ^ p * ‖iteratedFDeriv ℝ q (f2 : E → ℂ) y‖ +
                ‖e‖ ^ p * ‖iteratedFDeriv ℝ q (f2 : E → ℂ) y‖) := by ring
          _ ≤ (2 : ℝ) ^ p * (SchwartzMap.seminorm ℂ p q f2 +
                ‖e‖ ^ p * SchwartzMap.seminorm ℂ 0 q f2) := by
              gcongr
          _ = M := rfl
      simpa using hinner
    simpa using hbd
  have hmul : ‖x‖ ^ p * (|t| * ‖∫ s in (0 : ℝ)..1, s • ∫ u in (0 : ℝ)..1,
      iteratedFDeriv ℝ q (f2 : E → ℂ) (x - (u * (s * t)) • e)‖) ≤
      ‖x‖ ^ p * (|t| * (M / ‖x‖ ^ p)) := by
    gcongr
  refine hmul.trans_eq ?_
  field_simp [hxp.ne']

theorem centralDiffQuot_seminorm_bound (e : E) (f : 𝓢(E, ℂ)) (p q : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, t ≠ 0 → |t| ≤ 1 →
      SchwartzMap.seminorm ℂ p q (centralDiffQuot e t f - (-partialDeriv e f)) ≤ C * |t| := by
  obtain ⟨C, hC, hbd⟩ := backwardDiffQuot_seminorm_bound e f p q
  refine ⟨C, hC, fun t ht ht1 => ?_⟩
  have heq : centralDiffQuot e t f - (-partialDeriv e f) =
      ((2 : ℂ)⁻¹) • ((backwardDiffQuot e t f - (-partialDeriv e f)) +
        (backwardDiffQuot e (-t) f - (-partialDeriv e f))) := by
    rw [centralDiffQuot_eq_average e ht f]
    ext x
    simp only [sub_apply, neg_apply, smul_apply, add_apply, smul_eq_mul]
    ring
  rw [heq, map_smul_eq_mul]
  have hnorm : ‖(2 : ℂ)⁻¹‖ = (2 : ℝ)⁻¹ := by norm_num
  rw [hnorm]
  have htri := map_add_le_add (SchwartzMap.seminorm ℂ p q)
    (backwardDiffQuot e t f - (-partialDeriv e f))
    (backwardDiffQuot e (-t) f - (-partialDeriv e f))
  have h1 := hbd t ht ht1
  have h2 : SchwartzMap.seminorm ℂ p q (backwardDiffQuot e (-t) f - (-partialDeriv e f)) ≤ C * |t| := by
    simpa [abs_neg] using hbd (-t) (neg_ne_zero.mpr ht) (by simpa [abs_neg] using ht1)
  nlinarith

/-! ## Convergence in the Schwartz topology and in finite seminorm suprema -/

theorem tendsto_backwardDiffQuot (e : E) (f : 𝓢(E, ℂ)) :
    Tendsto (fun t : ℝ => backwardDiffQuot e t f) (𝓝[≠] 0) (𝓝 (-partialDeriv e f)) := by
  rw [(schwartz_withSeminorms ℂ E ℂ).tendsto_nhds _ _]
  intro ⟨p, q⟩ ε hε
  obtain ⟨C, hC, hbd⟩ := backwardDiffQuot_seminorm_bound e f p q
  have hlim : Tendsto (fun t : ℝ => C * |t|) (𝓝[≠] 0) (𝓝 0) := by
    have h0 : Tendsto (fun t : ℝ => C * |t|) (𝓝 0) (𝓝 (C * |(0 : ℝ)|)) :=
      (continuous_const.mul continuous_abs).tendsto 0
    simpa using h0.mono_left nhdsWithin_le_nhds
  have htend : Tendsto (fun t : ℝ => SchwartzMap.seminorm ℂ p q (backwardDiffQuot e t f - (-partialDeriv e f)))
      (𝓝[≠] 0) (𝓝 0) := by
    refine squeeze_zero'
      (Eventually.of_forall fun t => apply_nonneg (SchwartzMap.seminorm ℂ p q)
        (backwardDiffQuot e t f - (-partialDeriv e f))) ?_ hlim
    have hball : ∀ᶠ t : ℝ in 𝓝[≠] 0, t ≠ 0 ∧ |t| ≤ 1 := by
      have h1 : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), |t| < 1 :=
        (isOpen_lt continuous_abs continuous_const).mem_nhds (by simp)
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds h1] with t hne hlt
      exact ⟨hne, hlt.le⟩
    filter_upwards [hball] with t ⟨hne, hle⟩
    exact hbd t hne hle
  exact htend.eventually (gt_mem_nhds hε)

theorem tendsto_centralDiffQuot (e : E) (f : 𝓢(E, ℂ)) :
    Tendsto (fun t : ℝ => centralDiffQuot e t f) (𝓝[≠] 0) (𝓝 (-partialDeriv e f)) := by
  rw [(schwartz_withSeminorms ℂ E ℂ).tendsto_nhds _ _]
  intro ⟨p, q⟩ ε hε
  obtain ⟨C, hC, hbd⟩ := centralDiffQuot_seminorm_bound e f p q
  have hlim : Tendsto (fun t : ℝ => C * |t|) (𝓝[≠] 0) (𝓝 0) := by
    have h0 : Tendsto (fun t : ℝ => C * |t|) (𝓝 0) (𝓝 (C * |(0 : ℝ)|)) :=
      (continuous_const.mul continuous_abs).tendsto 0
    simpa using h0.mono_left nhdsWithin_le_nhds
  have htend : Tendsto (fun t : ℝ => SchwartzMap.seminorm ℂ p q (centralDiffQuot e t f - (-partialDeriv e f)))
      (𝓝[≠] 0) (𝓝 0) := by
    refine squeeze_zero'
      (Eventually.of_forall fun t => apply_nonneg (SchwartzMap.seminorm ℂ p q)
        (centralDiffQuot e t f - (-partialDeriv e f))) ?_ hlim
    have hball : ∀ᶠ t : ℝ in 𝓝[≠] 0, t ≠ 0 ∧ |t| ≤ 1 := by
      have h1 : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), |t| < 1 :=
        (isOpen_lt continuous_abs continuous_const).mem_nhds (by simp)
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds h1] with t hne hlt
      exact ⟨hne, hlt.le⟩
    filter_upwards [hball] with t ⟨hne, hle⟩
    exact hbd t hne hle
  exact htend.eventually (gt_mem_nhds hε)

theorem tendsto_gauge_backwardDiffQuot (e : E) (f : 𝓢(E, ℂ)) (s : Finset (ℕ × ℕ)) :
    Tendsto (fun t : ℝ => s.sup (schwartzSeminormFamily ℂ E ℂ) (backwardDiffQuot e t f - (-partialDeriv e f)))
      (𝓝[≠] 0) (𝓝 0) := by
  have hball : ∀ᶠ t : ℝ in 𝓝[≠] 0, t ≠ 0 ∧ |t| ≤ 1 := by
    have h1 : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), |t| < 1 :=
      (isOpen_lt continuous_abs continuous_const).mem_nhds (by simp)
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds h1] with t hne hlt
    exact ⟨hne, hlt.le⟩
  have hC : ∀ pq : ℕ × ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, t ≠ 0 → |t| ≤ 1 →
      SchwartzMap.seminorm ℂ pq.1 pq.2 (backwardDiffQuot e t f - (-partialDeriv e f)) ≤ C * |t| :=
    fun pq => backwardDiffQuot_seminorm_bound e f pq.1 pq.2
  choose C hC0 hCbd using hC
  let M : ℝ := ∑ pq ∈ s, C pq
  have hM : 0 ≤ M := Finset.sum_nonneg fun x _ => hC0 x
  have hlim : Tendsto (fun t : ℝ => M * |t|) (𝓝[≠] 0) (𝓝 0) := by
    have h0 : Tendsto (fun t : ℝ => M * |t|) (𝓝 0) (𝓝 (M * |(0 : ℝ)|)) :=
      (continuous_const.mul continuous_abs).tendsto 0
    simpa using h0.mono_left nhdsWithin_le_nhds
  refine squeeze_zero'
    (Eventually.of_forall fun t => apply_nonneg (s.sup (schwartzSeminormFamily ℂ E ℂ))
      (backwardDiffQuot e t f - (-partialDeriv e f))) ?_ hlim
  filter_upwards [hball] with t ⟨hne, hle⟩
  refine Seminorm.finset_sup_apply_le (mul_nonneg hM (abs_nonneg t)) fun pq hpq => ?_
  calc schwartzSeminormFamily ℂ E ℂ pq (backwardDiffQuot e t f - (-partialDeriv e f))
      ≤ C pq * |t| := hCbd pq t hne hle
    _ ≤ M * |t| := mul_le_mul_of_nonneg_right
        (Finset.single_le_sum (fun x _ => hC0 x) hpq) (abs_nonneg t)

theorem tendsto_gauge_centralDiffQuot (e : E) (f : 𝓢(E, ℂ)) (s : Finset (ℕ × ℕ)) :
    Tendsto (fun t : ℝ => s.sup (schwartzSeminormFamily ℂ E ℂ) (centralDiffQuot e t f - (-partialDeriv e f)))
      (𝓝[≠] 0) (𝓝 0) := by
  have hball : ∀ᶠ t : ℝ in 𝓝[≠] 0, t ≠ 0 ∧ |t| ≤ 1 := by
    have h1 : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), |t| < 1 :=
      (isOpen_lt continuous_abs continuous_const).mem_nhds (by simp)
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds h1] with t hne hlt
    exact ⟨hne, hlt.le⟩
  have hC : ∀ pq : ℕ × ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, t ≠ 0 → |t| ≤ 1 →
      SchwartzMap.seminorm ℂ pq.1 pq.2 (centralDiffQuot e t f - (-partialDeriv e f)) ≤ C * |t| :=
    fun pq => centralDiffQuot_seminorm_bound e f pq.1 pq.2
  choose C hC0 hCbd using hC
  let M : ℝ := ∑ pq ∈ s, C pq
  have hM : 0 ≤ M := Finset.sum_nonneg fun x _ => hC0 x
  have hlim : Tendsto (fun t : ℝ => M * |t|) (𝓝[≠] 0) (𝓝 0) := by
    have h0 : Tendsto (fun t : ℝ => M * |t|) (𝓝 0) (𝓝 (M * |(0 : ℝ)|)) :=
      (continuous_const.mul continuous_abs).tendsto 0
    simpa using h0.mono_left nhdsWithin_le_nhds
  refine squeeze_zero'
    (Eventually.of_forall fun t => apply_nonneg (s.sup (schwartzSeminormFamily ℂ E ℂ))
      (centralDiffQuot e t f - (-partialDeriv e f))) ?_ hlim
  filter_upwards [hball] with t ⟨hne, hle⟩
  refine Seminorm.finset_sup_apply_le (mul_nonneg hM (abs_nonneg t)) fun pq hpq => ?_
  calc schwartzSeminormFamily ℂ E ℂ pq (centralDiffQuot e t f - (-partialDeriv e f))
      ≤ C pq * |t| := hCbd pq t hne hle
    _ ≤ M * |t| := mul_le_mul_of_nonneg_right
        (Finset.single_le_sum (fun x _ => hC0 x) hpq) (abs_nonneg t)

end
end TargetExactClauses
