import TargetReconstruction.ProductInputs
import TargetReconstruction.BareLabels
import TargetReconstruction.OneSite.Difference
import TargetReconstruction.Bounds.Array
import TargetReconstruction.Bounds.Support
import TargetReconstruction.Bounds.Enlarge
import TargetReconstruction.Bounds.DiagonalBaire
import TargetReconstruction.PointsFromWords
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Bare-Only Centred-Difference `laws.derivative` Bridge (`BareDerivative`)

Directly addresses Point 3 of the `#2465` review:

Rather than asking `RawDifference` on `Z`-renormalized target fields `X.b u` (`Z * Paper.latticeField`),
we formulate an exact finite-lattice **centred-difference** relation `BareCentralDiff p N mix` on
**bare polynomial labels `Bare` ONLY**:
`bareField 0 U (mix m n (D μ v)) = (N / (2 p)) • (shift μ (bareField 0 · (mix m n v)) U - shiftInv μ (bareField 0 · (mix m n v)) U)`.

The pipeline is 100% self-contained on top of PR `#2474` + `Mathlib`:
1. **Double-FTC Schwartz convergence (`centralDiffQuot`)**: quantitative `O(|t|)` convergence in every
   Schwartz seminorm of `(f(x - t•e) - f(x + t•e)) / (2t)` to `-∂_e f`, with symmetric compact support
   containment (matching `TargetExactClauses.SchwartzDifference.centralDiffQuot`).
2. **Exact centred-difference summation by parts on `SiteFields` & `Bare`**:
   Constructs the explicit two-sided inverse `shiftInv N μ` of `OneSite.shift N μ`, proves exact
   centred summation by parts on `SiteFields`, and lifts it through `Bounds.enlargeNode` to
   `X.value` on bare labels `ι v` only.
3. **Transfer to target labels via `#2419`'s `NullReference`**:
   Using `IsBare X mix ι` and `NullReference X ι c β ref` (already present in `#2474`'s `ArrayCore`!),
   every raw label `r = X.b u + ι v` is replaced inside every cutoff limit `S m` by its bare
   representative `ι (ref u + v)`. Passage through `PeriodLimit` and the continuum quotient `π`
   (with bare projection `π (ι (D μ v)) = d μ (π (ι v))` and reference compatibility
   `d μ (π (X.b u)) = d μ (π (ι (ref u)))`) discharges `LowerLaws.derivative` for **all** `v : V`,
   including `Z`-renormalized target fields.
-/

set_option autoImplicit false
noncomputable section

namespace TargetProductBridge
open Filter Topology Set MeasureTheory Matrix Complex Paper
open TargetReconstruction TargetReconstruction.OneSite
open TargetReconstruction.Bounds TargetReconstruction.Bounds.Diagonal
open scoped BigOperators SchwartzMap ContDiff ComplexConjugate

/-! ## 1. Schwartz central difference quotients (double-FTC convergence to `-∂_e f`) -/

section SchwartzCentral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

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
  simp only [centralDiffQuot_apply, backwardDiffQuot_apply, _root_.smul_apply, _root_.add_apply,
    smul_eq_mul, neg_smul, sub_neg_eq_add, inv_neg, Complex.ofReal_neg, Complex.ofReal_inv,
    Complex.ofReal_mul, Complex.ofReal_ofNat]
  have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
  field_simp [htC]
  ring

theorem tsupport_compSubConstCLM_subset (v : E) (f : 𝓢(E, ℂ)) :
    tsupport (SchwartzMap.compSubConstCLM ℂ v f : E → ℂ) ⊆
      (fun x => x + v) '' tsupport (f : E → ℂ) := by
  have heq : (SchwartzMap.compSubConstCLM ℂ v f : E → ℂ) = fun x => f (x - v) := by
    funext x; simp [SchwartzMap.compSubConstCLM_apply]
  have hpre : tsupport (fun x : E => f (x - v)) ⊆
      (fun x : E => x - v) ⁻¹' tsupport (f : E → ℂ) :=
    tsupport_comp_subset_preimage (f : E → ℂ) (continuous_id.sub continuous_const)
  intro x hx
  rw [heq] at hx
  exact ⟨x - v, hpre hx, sub_add_cancel x v⟩

theorem tsupport_partialDeriv_subset (e : E) (f : 𝓢(E, ℂ)) :
    tsupport (partialDeriv e f : E → ℂ) ⊆ tsupport (f : E → ℂ) := by
  refine closure_minimal ?_ (isClosed_tsupport _)
  intro x hx
  by_contra hnot
  have hnhds : (tsupport (f : E → ℂ))ᶜ ∈ 𝓝 x :=
    (isClosed_tsupport _).isOpen_compl.mem_nhds hnot
  have hev : (f : E → ℂ) =ᶠ[𝓝 x] Function.const E (0 : ℂ) := by
    filter_upwards [hnhds] with y hy
    exact image_eq_zero_of_notMem_tsupport hy
  have hd : fderiv ℝ (f : E → ℂ) x = 0 := by
    rw [hev.fderiv_eq, fderiv_const]; rfl
  exact hx (by simp [partialDeriv_apply, hd])

theorem tsupport_centralDiffQuot_subset {K : Set E} (e : E) (t : ℝ) (f : 𝓢(E, ℂ))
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

private lemma iteratedFDeriv_compSubConst (q : ℕ) (v : E) (f : 𝓢(E, ℂ)) (x : E) :
    iteratedFDeriv ℝ q (SchwartzMap.compSubConstCLM ℂ v f : E → ℂ) x =
      iteratedFDeriv ℝ q (f : E → ℂ) (x - v) := by
  induction q generalizing x with
  | zero =>
    ext m; simp [iteratedFDeriv_zero_apply, SchwartzMap.compSubConstCLM_apply]
  | succ q ih =>
    have hfun : iteratedFDeriv ℝ q (SchwartzMap.compSubConstCLM ℂ v f : E → ℂ) =
        fun y => iteratedFDeriv ℝ q (f : E → ℂ) (y - v) := funext ih
    ext m
    rw [iteratedFDeriv_succ_apply_left, iteratedFDeriv_succ_apply_left, hfun, fderiv_comp_sub]

private lemma iteratedFDeriv_partialDeriv (q : ℕ) (e : E) (f : 𝓢(E, ℂ)) (x : E) :
    iteratedFDeriv ℝ q (partialDeriv e f : E → ℂ) x =
      fderiv ℝ (iteratedFDeriv ℝ q (f : E → ℂ)) x e := by
  induction q generalizing x with
  | zero =>
    have h0 : iteratedFDeriv ℝ 0 (f : E → ℂ) =
        (continuousMultilinearCurryFin0 ℝ E ℂ).symm ∘ (f : E → ℂ) := by
      ext y m; simp [iteratedFDeriv_zero_apply]
    have hd : HasFDerivAt (iteratedFDeriv ℝ 0 (f : E → ℂ))
        ((continuousMultilinearCurryFin0 ℝ E ℂ).symm.toContinuousLinearMap.comp
          (fderiv ℝ (f : E → ℂ) x)) x := by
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
    have hg_smooth : ContDiff ℝ (2 : ℕ∞) g :=
      (f.smooth (2 + q)).iteratedFDeriv_right le_rfl
    have hg_fderiv_diff : DifferentiableAt ℝ (fderiv ℝ g) x := by
      have h1 : ContDiff ℝ (1 : ℕ∞) (fderiv ℝ g) :=
        hg_smooth.fderiv_right (show ((1 : ℕ∞) : WithTop ℕ∞) + 1 ≤ (2 : ℕ∞) by norm_num)
      exact h1.differentiable one_ne_zero x
    have hsymm : IsSymmSndFDerivAt ℝ g x :=
      hg_smooth.contDiffAt.isSymmSndFDerivAt (by simp)
    have hd_lhs : HasFDerivAt (fun y => fderiv ℝ g y e)
        ((ContinuousLinearMap.apply ℝ (E [×q]→L[ℝ] ℂ) e).comp (fderiv ℝ (fderiv ℝ g) x)) x :=
      (ContinuousLinearMap.apply ℝ (E [×q]→L[ℝ] ℂ) e).hasFDerivAt.comp x
        hg_fderiv_diff.hasFDerivAt
    have h_lhs : fderiv ℝ (fun y => fderiv ℝ g y e) x =
        (ContinuousLinearMap.apply ℝ (E [×q]→L[ℝ] ℂ) e).comp (fderiv ℝ (fderiv ℝ g) x) :=
      hd_lhs.fderiv
    let curryCLM : (E →L[ℝ] E [×q]→L[ℝ] ℂ) →L[ℝ] E [×q + 1]→L[ℝ] ℂ :=
      (continuousMultilinearCurryLeftEquiv ℝ
        (fun _ : Fin (q + 1) => E) ℂ).symm.toLinearIsometry.toContinuousLinearMap
    have h_rhs : fderiv ℝ (iteratedFDeriv ℝ (q + 1) (f : E → ℂ)) x =
        curryCLM.comp (fderiv ℝ (fderiv ℝ g) x) := by
      have hsucc : iteratedFDeriv ℝ (q + 1) (f : E → ℂ) = curryCLM ∘ fderiv ℝ g :=
        iteratedFDeriv_succ_eq_comp_left
      rw [hsucc]
      exact (curryCLM.hasFDerivAt.comp x hg_fderiv_diff.hasFDerivAt).fderiv
    ext m
    rw [iteratedFDeriv_succ_apply_left, hfun, h_lhs, h_rhs]
    exact congrArg (fun L => L (Fin.tail m)) (hsymm.eq (m 0) e)

private lemma hasDerivAt_iteratedFDeriv_sub_smul (q : ℕ) (e : E) (f : 𝓢(E, ℂ)) (x : E) (c : ℝ)
    (s : ℝ) :
    HasDerivAt (fun r : ℝ => iteratedFDeriv ℝ q (f : E → ℂ) (x - (r * c) • e))
      ((-c) • iteratedFDeriv ℝ q (partialDeriv e f : E → ℂ) (x - (s * c) • e)) s := by
  have hg_smooth : ContDiff ℝ (1 : ℕ∞) (iteratedFDeriv ℝ q (f : E → ℂ)) :=
    (f.smooth (1 + q)).iteratedFDeriv_right le_rfl
  have hg : DifferentiableAt ℝ (iteratedFDeriv ℝ q (f : E → ℂ)) (x - (s * c) • e) :=
    hg_smooth.differentiable one_ne_zero _
  have hline : HasDerivAt (fun r : ℝ => x - (r * c) • e) ((-c) • e) s := by
    have h1 : HasDerivAt (fun r : ℝ => r * c) c s := by simpa using (hasDerivAt_id s).mul_const c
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
  have hlin : iteratedFDeriv ℝ q
      ((backwardDiffQuot e t f + partialDeriv e f : 𝓢(E, ℂ)) : E → ℂ) x =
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
        iteratedFDeriv ℝ q
            (t⁻¹ • ((SchwartzMap.compSubConstCLM ℂ (t • e) f : E → ℂ) - (f : E → ℂ))) x =
          t⁻¹ • iteratedFDeriv ℝ q
            ((SchwartzMap.compSubConstCLM ℂ (t • e) f : E → ℂ) - (f : E → ℂ)) x :=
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
      t⁻¹ • (iteratedFDeriv ℝ q (f : E → ℂ) (x - t • e) - iteratedFDeriv ℝ q (f : E → ℂ) x) +
          h1 x =
        ∫ s in (0 : ℝ)..1, (h1 x - h1 (x - (s * t) • e)) := by
    rw [← hftc1, intervalIntegral.integral_smul, smul_smul, mul_neg, inv_mul_cancel₀ ht,
      neg_one_smul]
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
  let M : ℝ :=
    (2 : ℝ) ^ p * (SchwartzMap.seminorm ℂ p q f2 + ‖e‖ ^ p * SchwartzMap.seminorm ℂ 0 q f2)
  have hM : 0 ≤ M := by dsimp [M]; positivity
  refine ⟨M, hM, fun t ht ht1 => ?_⟩
  rw [sub_neg_eq_add]
  refine SchwartzMap.seminorm_le_bound ℂ p q _ (mul_nonneg hM (abs_nonneg t)) fun x => ?_
  by_cases hxp0 : ‖x‖ ^ p = 0
  · rw [hxp0, zero_mul]; exact mul_nonneg hM (abs_nonneg t)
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
        rw [uIoc_of_le zero_le_one] at hs; exact ⟨hs.1.le, hs.2⟩
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs01.1]
      have hle1 : s * ‖∫ u in (0 : ℝ)..1,
            iteratedFDeriv ℝ q (f2 : E → ℂ) (x - (u * (s * t)) • e)‖ ≤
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
          rw [uIoc_of_le zero_le_one] at hu; exact ⟨hu.1.le, hu.2⟩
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
                ‖e‖ ^ p * SchwartzMap.seminorm ℂ 0 q f2) := by gcongr
          _ = M := rfl
      simpa using hinner
    simpa using hbd
  have hmul : ‖x‖ ^ p * (|t| * ‖∫ s in (0 : ℝ)..1, s • ∫ u in (0 : ℝ)..1,
      iteratedFDeriv ℝ q (f2 : E → ℂ) (x - (u * (s * t)) • e)‖) ≤
      ‖x‖ ^ p * (|t| * (M / ‖x‖ ^ p)) := by gcongr
  refine hmul.trans_eq ?_
  field_simp [hxp.ne']

/-- Quantitative `O(|t|)` convergence of `centralDiffQuot` to `-partialDeriv e f` in every
Schwartz seminorm (via double FTC). -/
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
    simp only [_root_.sub_apply, _root_.neg_apply, _root_.smul_apply, _root_.add_apply, smul_eq_mul]
    ring
  rw [heq, map_smul_eq_mul]
  have hnorm : ‖(2 : ℂ)⁻¹‖ = (2 : ℝ)⁻¹ := by norm_num
  rw [hnorm]
  have htri := map_add_le_add (SchwartzMap.seminorm ℂ p q)
    (backwardDiffQuot e t f - (-partialDeriv e f))
    (backwardDiffQuot e (-t) f - (-partialDeriv e f))
  have h1 := hbd t ht ht1
  have h2 : SchwartzMap.seminorm ℂ p q (backwardDiffQuot e (-t) f - (-partialDeriv e f)) ≤
      C * |t| := by
    simpa [abs_neg] using hbd (-t) (neg_ne_zero.mpr ht) (by simpa [abs_neg] using ht1)
  nlinarith

/-- Convergence of `centralDiffQuot e t f` to `-partialDeriv e f` in the Schwartz topology. -/
theorem tendsto_centralDiffQuot (e : E) (f : 𝓢(E, ℂ)) :
    Tendsto (fun t : ℝ => centralDiffQuot e t f) (𝓝[≠] 0) (𝓝 (-partialDeriv e f)) := by
  rw [(schwartz_withSeminorms ℂ E ℂ).tendsto_nhds _ _]
  intro ⟨p, q⟩ ε hε
  obtain ⟨C, hC, hbd⟩ := centralDiffQuot_seminorm_bound e f p q
  have hlim : Tendsto (fun t : ℝ => C * |t|) (𝓝[≠] 0) (𝓝 0) := by
    have h0 : Tendsto (fun t : ℝ => C * |t|) (𝓝 0) (𝓝 (C * |(0 : ℝ)|)) :=
      (continuous_const.mul continuous_abs).tendsto 0
    simpa using h0.mono_left nhdsWithin_le_nhds
  have htend : Tendsto
      (fun t : ℝ => SchwartzMap.seminorm ℂ p q (centralDiffQuot e t f - (-partialDeriv e f)))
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

private theorem exists_compact_shift_neighborhood [FiniteDimensional ℝ E]
    {K₀ U : Set E} (hK₀ : IsCompact K₀) (hU : IsOpen U) (hKU : K₀ ⊆ U) (e : E) :
    ∃ (K : Set E) (δ : ℝ), IsCompact K ∧ K₀ ⊆ K ∧ K ⊆ U ∧ 0 < δ ∧
      ∀ y ∈ K₀, ∀ t : ℝ, |t| ≤ δ → y + t • e ∈ K := by
  rcases K₀.eq_empty_or_nonempty with rfl | hne
  · exact ⟨∅, 1, isCompact_empty, Subset.rfl, empty_subset _, one_pos, fun _ hy => False.elim hy⟩
  · obtain ⟨r, hr, hthick⟩ := hK₀.exists_thickening_subset_open hU hKU
    refine ⟨Metric.cthickening (r / 2) K₀, r / (2 * (‖e‖ + 1)), hK₀.cthickening,
      Metric.self_subset_cthickening K₀,
      (Metric.cthickening_subset_thickening' hr (half_lt_self hr) K₀).trans hthick,
      by positivity, fun y hy t ht => ?_⟩
    have hdist : dist (y + t • e) y ≤ r / 2 := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
      have h1 : |t| * ‖e‖ ≤ (r / (2 * (‖e‖ + 1))) * ‖e‖ :=
        mul_le_mul_of_nonneg_right ht (norm_nonneg e)
      have h2 : (r / (2 * (‖e‖ + 1))) * ‖e‖ ≤ r / 2 := by
        rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) two_pos]
        nlinarith [norm_nonneg e]
      exact h1.trans h2
    exact Metric.closedBall_subset_cthickening hy (r / 2) hdist

end SchwartzCentral

/-! ## 2. Inverse lattice step `shiftInv` and exact centred-difference summation by parts -/

section LatticeCentral

variable {N : ℕ+}

/-- Inverse of `stepLinks μ` on `GaugeField (N * 2)`. -/
def invStepLinks (μ : Fin 4) (U : GaugeField (N * 2)) : GaugeField (N * 2) :=
  fun e => U (e.1 - unitStep μ - unitStep μ, e.2)

theorem stepLinks_invStepLinks (μ : Fin 4) (U : GaugeField (N * 2)) :
    stepLinks μ (invStepLinks μ U) = U := by
  funext ⟨x, ν⟩
  simp only [stepLinks, invStepLinks]
  congr 2
  abel

theorem invStepLinks_stepLinks (μ : Fin 4) (U : GaugeField (N * 2)) :
    invStepLinks μ (stepLinks μ U) = U := by
  funext ⟨x, ν⟩
  simp only [stepLinks, invStepLinks]
  congr 2
  abel

open Classical in
/-- Inverse of `stepGluino μ` on `Grassmann N`. -/
def invStepGluino (μ : Fin 4) : Grassmann N →ₐ[ℂ] Grassmann N :=
  ExteriorAlgebra.map
    ((Pi.basisFun ℂ (Component N)).constr ℂ fun p =>
      OneSite.sign μ (p.1 - unitStep μ) • (Pi.single (p.1 - unitStep μ, p.2) 1 : Component N → ℂ))

private lemma sign_mul_self (μ : Fin 4) (x : Lattice N) :
    OneSite.sign μ x * OneSite.sign μ x = 1 := by
  unfold OneSite.sign
  split <;> norm_num

private lemma invStepGluino_generator (μ : Fin 4) (x : Lattice N) (a : Fin 4 × Fin 3) :
    invStepGluino μ (gluino (x, a)) =
      OneSite.sign μ (x - unitStep μ) • gluino (x - unitStep μ, a) := by
  unfold invStepGluino gluino
  rw [ExteriorAlgebra.map_apply_ι]
  have h1 : ((Pi.basisFun ℂ (Component N)).constr ℂ fun p =>
        OneSite.sign μ (p.1 - unitStep μ) •
          (Pi.single (p.1 - unitStep μ, p.2) 1 : Component N → ℂ))
      (Pi.single (x, a) 1) =
      OneSite.sign μ (x - unitStep μ) • (Pi.single (x - unitStep μ, a) 1 : Component N → ℂ) := by
    simp
  rw [h1, map_smul]

theorem stepGluino_invStepGluino (μ : Fin 4) (g : Grassmann N) :
    stepGluino μ (invStepGluino μ g) = g := by
  have he : (stepGluino (N := N) μ).comp (invStepGluino μ) = AlgHom.id ℂ _ := by
    apply ExteriorAlgebra.hom_ext
    apply (Pi.basisFun ℂ (Component N)).ext
    rintro ⟨x, a⟩
    rw [Pi.basisFun_apply]
    change stepGluino μ (invStepGluino μ (gluino (x, a))) = gluino (x, a)
    rw [invStepGluino_generator, map_smul, OneSite.shift_generator, sub_add_cancel,
      smul_smul, sign_mul_self, one_smul]
  exact DFunLike.congr_fun he g

theorem invStepGluino_stepGluino (μ : Fin 4) (g : Grassmann N) :
    invStepGluino μ (stepGluino μ g) = g := by
  have he : (invStepGluino (N := N) μ).comp (stepGluino μ) = AlgHom.id ℂ _ := by
    apply ExteriorAlgebra.hom_ext
    apply (Pi.basisFun ℂ (Component N)).ext
    rintro ⟨x, a⟩
    rw [Pi.basisFun_apply]
    change invStepGluino μ (stepGluino μ (gluino (x, a))) = gluino (x, a)
    rw [OneSite.shift_generator, map_smul, invStepGluino_generator, add_sub_cancel_right,
      smul_smul, sign_mul_self, one_smul]
  exact DFunLike.congr_fun he g

/-- Explicit two-sided inverse of `OneSite.shift N μ` on `OneSite.Obs N`. -/
def shiftInv (N : ℕ+) (μ : Fin 4) : Module.End ℂ (OneSite.Obs N) where
  toFun O U := invStepGluino μ (O (invStepLinks μ U))
  map_add' _ _ := funext fun _ => map_add (invStepGluino μ) _ _
  map_smul' _ _ := funext fun _ => map_smul (invStepGluino μ) _ _

theorem shift_shiftInv (N : ℕ+) (μ : Fin 4) (O : OneSite.Obs N) :
    OneSite.shift N μ (shiftInv N μ O) = O := by
  funext U
  change stepGluino μ (invStepGluino μ (O (invStepLinks μ (stepLinks μ U)))) = O U
  rw [invStepLinks_stepLinks, stepGluino_invStepGluino]

theorem shiftInv_shift (N : ℕ+) (μ : Fin 4) (O : OneSite.Obs N) :
    shiftInv N μ (OneSite.shift N μ O) = O := by
  funext U
  change invStepGluino μ (stepGluino μ (O (stepLinks μ (invStepLinks μ U)))) = O U
  rw [stepLinks_invStepLinks, invStepGluino_stepGluino]

theorem shift_injective (N : ℕ+) (μ : Fin 4) : Function.Injective (OneSite.shift N μ) :=
  fun _ _ h => by simpa [shiftInv_shift] using congrArg (shiftInv N μ) h

private lemma central_diff_parity {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V}
    (F : SiteFields o N) (μ : Fin 4) (v v' : V) (r : ℂ) (x : Lattice N)
    (h : OneSite.shift N μ (F.φ v' x) =
      r • (OneSite.shift N μ (OneSite.shift N μ (F.φ v x)) - F.φ v x)) :
    OneSite.shift N μ (F.φ (o.par v') x) =
      r • (OneSite.shift N μ (OneSite.shift N μ (F.φ (o.par v) x)) - F.φ (o.par v) x) := by
  have e (w : V) : F.φ (o.par w) x = OneSite.parity N (F.φ w x) := funext (F.parity w x)
  have hc := OneSite.shift_parity (N := N) μ
  have h1 : OneSite.shift N μ (OneSite.parity N (F.φ v' x)) =
      OneSite.parity N (OneSite.shift N μ (F.φ v' x)) := by
    change (OneSite.shift N μ * OneSite.parity N) (F.φ v' x) =
      (OneSite.parity N * OneSite.shift N μ) (F.φ v' x)
    rw [hc.eq]
  have h2 : OneSite.shift N μ (OneSite.shift N μ (OneSite.parity N (F.φ v x))) =
      OneSite.parity N (OneSite.shift N μ (OneSite.shift N μ (F.φ v x))) := by
    have ha : OneSite.shift N μ (OneSite.parity N (F.φ v x)) =
        OneSite.parity N (OneSite.shift N μ (F.φ v x)) := by
      change (OneSite.shift N μ * OneSite.parity N) _ = (OneSite.parity N * OneSite.shift N μ) _
      rw [hc.eq]
    rw [ha]
    change (OneSite.shift N μ * OneSite.parity N) _ = (OneSite.parity N * OneSite.shift N μ) _
    rw [hc.eq]
  rw [e, e, h1, h2, h, map_smul, map_sub]

private lemma central_diff_all {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V}
    (F : SiteFields o N) (μ : Fin 4) (v v' : V) (r : ℂ)
    (h : OneSite.shift N μ (F.φ v' 0) =
      r • (OneSite.shift N μ (OneSite.shift N μ (F.φ v 0)) - F.φ v 0)) (x : Lattice N) :
    OneSite.shift N μ (F.φ v' x) =
      r • (OneSite.shift N μ (OneSite.shift N μ (F.φ v x)) - F.φ v x) := by
  classical
  refine OneSite.siteInduction
    (fun y => OneSite.shift N μ (F.φ v' y) =
      r • (OneSite.shift N μ (OneSite.shift N μ (F.φ v y)) - F.φ v y)) h ?_ x
  intro y ν ih
  rw [OneSite.fieldNext F ν y v', OneSite.fieldNext F ν y v]
  have hcomm := (OneSite.shift_comm (N := N) ν μ).symm
  have hsw : ∀ O : OneSite.Obs N, OneSite.shift N μ (OneSite.shift N ν O) =
      OneSite.shift N ν (OneSite.shift N μ O) := fun O => by
    change (OneSite.shift N μ * OneSite.shift N ν) O = (OneSite.shift N ν * OneSite.shift N μ) O
    rw [hcomm.eq]
  by_cases hs : AtSeam ν y
  · rw [if_pos hs, if_pos hs, hsw, hsw, hsw, central_diff_parity F μ v v' r y ih, map_smul,
      map_sub]
  · rw [if_neg hs, if_neg hs, hsw, hsw, hsw, ih, map_smul, map_sub]

private lemma smeared_shift {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V}
    (F : SiteFields o N) {d : ℝ} (hd : 0 < d) (μ : Fin 4) (v : V) (f g : Test)
    (h : ∀ y, g (y + (d / N) • EuclideanSpace.single μ 1) = f y) :
    OneSite.shift N μ (F.smeared d v f) = F.smeared d v g := by
  classical
  funext U
  change stepGluino μ (F.smeared d v f (stepLinks μ U)) = F.smeared d v g U
  rw [SiteFields.smeared, SiteFields.smeared, map_sum]
  refine Fintype.sum_equiv (Equiv.addRight (unitStep μ)) _ _ fun x => ?_
  simp only [Equiv.coe_addRight, map_smul, map_add, F.step,
    wrappedStep N d true μ x f g hd h, wrappedStep N d false μ x f g hd h]
  by_cases hx : AtSeam μ x
  · simp only [if_pos hx, OneSite.parTwice, Bool.not_true, Bool.not_false]
    rw [add_comm]
  · simp only [if_neg hx]

private lemma smeared_test_linear {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V}
    (F : SiteFields o N) {d : ℝ} (hd : 0 < d) (v : V) (r : ℂ) (g₁ g₂ : Test)
    (U : GaugeField (N * 2)) :
    F.smeared d v (r • (g₁ - g₂)) U = r • (F.smeared d v g₁ U - F.smeared d v g₂ U) := by
  have w (b : Bool) (y : Space) :
      wrapped d b (r • (g₁ - g₂)) y = r * (wrapped d b g₁ y - wrapped d b g₂ y) := by
    let hw : Test →ₗ[ℂ] ℂ :=
      { toFun := fun t => wrapped d b t y
        map_add' := (wrappedLinear d b y hd).1
        map_smul' := (wrappedLinear d b y hd).2 }
    change hw (r • (g₁ - g₂)) = r * (hw g₁ - hw g₂)
    rw [map_smul, map_sub, smul_eq_mul]
  simp only [SiteFields.smeared, ← Finset.sum_sub_distrib, Finset.smul_sum, w, mul_smul, sub_smul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← smul_sub, smul_comm r, ← smul_add, sub_add_sub_comm]

/-- Exact finite-lattice **centred-difference** summation by parts on `SiteFields`:
moving `(φ(+e_μ) - φ(-e_μ)) / (2a)` off a local field transfers it onto the test function
as `centralDiffQuot (EuclideanSpace.single μ 1) (d / N) f`. -/
theorem siteFields_central_difference {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V}
    (F : SiteFields o N) {d : ℝ} (β : ℝ) (c : SU2 → ℝ) (μ : Fin 4) (v v' : V) (hd : 0 < d)
    (hv : ∀ U, F.φ v' 0 U =
      ((N / (2 * d) : ℝ) : ℂ) • (OneSite.shift N μ (F.φ v 0) U - shiftInv N μ (F.φ v 0) U))
    (u u' : Word V) (f : Test) :
    F.value d β c (u ++ (v', f) :: u') =
      F.value d β c
        (u ++ (v, centralDiffQuot (EuclideanSpace.single μ 1) (d / N) f) :: u') := by
  let r : ℂ := ((N / (2 * d) : ℝ) : ℂ)
  have h0 : OneSite.shift N μ (F.φ v' 0) =
      r • (OneSite.shift N μ (OneSite.shift N μ (F.φ v 0)) - F.φ v 0) := by
    have hfun : F.φ v' 0 = r • (OneSite.shift N μ (F.φ v 0) - shiftInv N μ (F.φ v 0)) :=
      funext hv
    rw [hfun, map_smul, map_sub, shift_shiftInv]
  have hsmeared_shift :
      OneSite.shift N μ (F.smeared d v' f) =
        r • (OneSite.shift N μ (OneSite.shift N μ (F.smeared d v f)) - F.smeared d v f) := by
    funext U
    change stepGluino μ (F.smeared d v' f (stepLinks μ U)) =
      r • (stepGluino μ (stepGluino μ (F.smeared d v f (stepLinks μ (stepLinks μ U)))) -
        F.smeared d v f U)
    simp only [SiteFields.smeared, map_sum, map_smul, map_add, ← Finset.sum_sub_distrib,
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hx := central_diff_all F μ v v' r h0 x
    have hxp := central_diff_parity F μ v v' r x hx
    have hxU : stepGluino μ (F.φ v' x (stepLinks μ U)) =
        r • (stepGluino μ (stepGluino μ (F.φ v x (stepLinks μ (stepLinks μ U)))) - F.φ v x U) :=
      congrFun hx U
    have hxpU : stepGluino μ (F.φ (o.par v') x (stepLinks μ U)) =
        r • (stepGluino μ (stepGluino μ (F.φ (o.par v) x (stepLinks μ (stepLinks μ U)))) -
          F.φ (o.par v) x U) :=
      congrFun hxp U
    rw [hxU, hxpU, ← smul_sub, smul_comm r, smul_comm _ r, smul_comm (wrapped d false _ _) r,
      ← smul_add, smul_sub, smul_sub, sub_add_sub_comm]
  let e : Space := EuclideanSpace.single μ (1 : ℝ)
  let gPos : Test := SchwartzMap.compSubConstCLM ℂ ((d / N) • e) f
  let gNeg : Test := SchwartzMap.compSubConstCLM ℂ (-((d / N) • e)) f
  have hS1 : OneSite.shift N μ (F.smeared d v f) = F.smeared d v gPos :=
    smeared_shift F hd μ v f gPos (fun y => by simp [gPos, e])
  have hS2 : OneSite.shift N μ (F.smeared d v gNeg) = F.smeared d v f :=
    smeared_shift F hd μ v gNeg f (fun y => by simp [gNeg, e, sub_neg_eq_add])
  have hr_eq : (((2 * (d / (N : ℝ)))⁻¹ : ℝ) : ℂ) = r := by
    have h1 : (2 * (d / (N : ℝ)))⁻¹ = (N : ℝ) / (2 * d) := by
      field_simp [hd.ne', (show (N : ℝ) ≠ 0 by exact_mod_cast N.ne_zero)]
    rw [h1]
  have hcent_eq : centralDiffQuot e (d / N) f = r • (gPos - gNeg) := by
    unfold centralDiffQuot
    rw [hr_eq]
  have hS_eq : OneSite.shift N μ (F.smeared d v' f) =
      OneSite.shift N μ (F.smeared d v (centralDiffQuot e (d / N) f)) := by
    rw [hsmeared_shift, hS1, ← hS2, ← map_sub, ← map_smul]
    congr 1
    funext U
    rw [hcent_eq, smeared_test_linear F hd v r gPos gNeg U]
    rfl
  have hsmeared_eq : F.smeared d v' f = F.smeared d v (centralDiffQuot e (d / N) f) :=
    shift_injective N μ hS_eq
  unfold SiteFields.value
  congr 1
  funext U
  simp only [List.map_append, List.map_cons, congrFun hsmeared_eq U, e]

end LatticeCentral

/-! ## 3. Bare-only centred-difference hypothesis (`BareCentralDiff`) -/

/-- Exact finite-lattice **centred-difference** operator on **bare polynomial labels `Bare` ONLY**.
Neither `Z` nor `Paper.latticeField` nor `X.b u` appears anywhere in this hypothesis: target labels
inherit the continuum derivative law through `#2419`'s `NullReference`. -/
structure BareCentralDiff (p : ℕ → ℝ) (N : ℕ → ℕ → ℕ+)
    (mix : ℕ → ℕ → Bare →ₗ[ℂ] Bare) where
  D : Fin 4 → Bare →ₗ[ℂ] Bare
  lat : ∀ μ (v : Bare), ∀ᶠ m in atTop, ∀ᶠ n in atTop, ∀ U : GaugeField (N m n * 2),
    bareField (N := N m n) 0 U (mix m n (D μ v)) =
      ((N m n / (2 * p m) : ℝ) : ℂ) •
        (OneSite.shift (N m n) μ (fun V => bareField (N := N m n) 0 V (mix m n v)) U -
         shiftInv (N m n) μ (fun V => bareField (N := N m n) 0 V (mix m n v)) U)

/-- `BareCentralDiff` passes cleanly to arbitrary period (`ψ`) and cutoff (`φ`) subsequences. -/
def BareCentralDiff.thin {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+} {mix : ℕ → ℕ → Bare →ₗ[ℂ] Bare}
    (hD : BareCentralDiff p N mix) {ψ φ : ℕ → ℕ} (hψ : StrictMono ψ) (hφ : StrictMono φ) :
    BareCentralDiff (fun m => p (ψ m)) (fun m n => N (ψ m) (φ n))
      (fun m n => mix (ψ m) (φ n)) where
  D := hD.D
  lat μ v := (hψ.tendsto_atTop.eventually (hD.lat μ v)).mono fun _ hm =>
    hφ.tendsto_atTop.eventually hm

private theorem right_neg_one : RightAngle (-1) (-1) := by
  have e : (-1 : SL2).val ∈ unitaryGroup (Fin 2) ℂ := by simp [mem_unitaryGroup_iff]
  exact ⟨e, e, 1, fun y => by simp, fun μ ν => by by_cases h : μ = ν <;> simp [Matrix.one_apply, h]⟩

/-- Summation by parts for `RawArray.value` on **bare labels `ι v` only**, obtained from
`siteFields_central_difference` via `Bounds.enlargeNode`. -/
theorem rawArray_bare_central_difference
    {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+} {Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ}
    {mix : ℕ → ℕ → Bare →ₗ[ℂ] Bare} {X : RawArray p N Z} {ι : Bare →ₗ[ℂ] X.R}
    (hb : IsBare X mix ι) (c : SU2 → ℝ) (β : ℕ → ℕ → ℝ) (m n : ℕ)
    (hd : 0 < p m) (μ : Fin 4) (v v' : Bare)
    (hdiff : ∀ U : GaugeField (N m n * 2),
      bareField (N := N m n) 0 U (mix m n v') =
        ((N m n / (2 * p m) : ℝ) : ℂ) •
          (OneSite.shift (N m n) μ (fun V => bareField (N := N m n) 0 V (mix m n v)) U -
           shiftInv (N m n) μ (fun V => bareField (N := N m n) 0 V (mix m n v)) U))
    (u u' : Word X.R) (f : Test) :
    X.value c β m n (u ++ (ι v', f) :: u') =
      X.value c β m n
        (u ++ (ι v, centralDiffQuot (EuclideanSpace.single μ 1) (p m / N m n) f) :: u') := by
  obtain ⟨V, _, _, o, ev, hcov⟩ := enlargeNode p N Z X
  have hpar : ∀ q : V, ev (o.par q) = X.turn (-1, -1) • ev q :=
    hcov.rot (-1) (-1) right_neg_one
  let F : SiteFields o (N m n) :=
    { φ := (X.Φ m n).comp ev
      tame := fun q => X.tame m n (ev q)
      parity := fun q x U => by rw [LinearMap.comp_apply, hpar]; exact X.parity m n (ev q) x U
      step := fun ν q x U => by simp only [LinearMap.comp_apply, X.step, apply_ite ev, hpar] }
  let lift : X.R → V := fun q => (hcov.onto q).choose
  have hlift : ∀ q, ev (lift q) = q := fun q => (hcov.onto q).choose_spec
  let lu : Word V := u.map fun e => (lift e.1, e.2)
  let lu' : Word V := u'.map fun e => (lift e.1, e.2)
  have hval : ∀ w : Word V,
      F.value (p m) (β m n) c w = X.value c β m n (w.map fun e => (ev e.1, e.2)) := fun w => by
    simp only [SiteFields.value, SiteFields.smeared, RawArray.value, List.map_map,
      Function.comp_def, F, LinearMap.comp_apply, hpar]
  have hphi_v : F.φ (lift (ι v)) 0 = fun U => bareField (N := N m n) 0 U (mix m n v) := by
    funext U
    simp only [F, LinearMap.comp_apply, hlift, hb.field]
  have hphi_v' : ∀ U, F.φ (lift (ι v')) 0 U =
      ((N m n / (2 * p m) : ℝ) : ℂ) •
        (OneSite.shift (N m n) μ (F.φ (lift (ι v)) 0) U -
         shiftInv (N m n) μ (F.φ (lift (ι v)) 0) U) := fun U => by
    simp only [F, LinearMap.comp_apply, hlift, hb.field, hphi_v]
    exact hdiff U
  have hstep := siteFields_central_difference F (β m n) c μ (lift (ι v)) (lift (ι v')) hd
    hphi_v' lu lu' f
  rw [hval, hval] at hstep
  have hlu : lu.map (fun e => (ev e.1, e.2)) = u := by
    simp [lu, List.map_map, Function.comp_def, hlift]
  have hlu' : lu'.map (fun e => (ev e.1, e.2)) = u' := by
    simp [lu', List.map_map, Function.comp_def, hlift]
  simpa [List.map_append, List.map_cons, hlu, hlu', hlift] using hstep

/-! ## 4. Word-splitting, `InSpace`, and `NullReference` slot replacement -/

private lemma word_split {α : Type} {k : ℕ} (v : Fin k → α) (g : Fin k → Test) (i : Fin k) :
    ∃ (u u' : Word α),
      (∀ (a : α) (f : Test),
        Bounds.word (Function.update v i a) (Function.update g i f) = u ++ (a, f) :: u') := by
  let u : Word α := List.ofFn fun j : Fin i.val =>
    (v ⟨j.val, lt_trans j.isLt i.isLt⟩, g ⟨j.val, lt_trans j.isLt i.isLt⟩)
  let u' : Word α := List.ofFn fun j : Fin (k - i.val - 1) =>
    (v ⟨i.val + 1 + j.val, by omega⟩, g ⟨i.val + 1 + j.val, by omega⟩)
  refine ⟨u, u', fun a f => ?_⟩
  refine List.ext_getElem ?_ ?_
  · simp [Bounds.word, u, u']; omega
  · intro idx h1 h2
    have hidx : idx < k := by simpa [Bounds.word] using h1
    simp only [Bounds.word, List.getElem_ofFn]
    by_cases hlt : idx < i.val
    · have hne : (⟨idx, hidx⟩ : Fin k) ≠ i := fun h => hlt.ne (congrArg Fin.val h)
      rw [List.getElem_append_left (by simp [u, hlt])]
      simp [u, Function.update_of_ne hne]
    · by_cases heq : idx = i.val
      · have hfin : (⟨idx, hidx⟩ : Fin k) = i := Fin.ext heq
        rw [List.getElem_append_right (by simp [u]; omega)]
        have hzero : idx - u.length = 0 := by simp [u]; omega
        simp [hzero, hfin]
      · have hgt : i.val < idx := by omega
        have hne : (⟨idx, hidx⟩ : Fin k) ≠ i := fun h => hgt.ne' (congrArg Fin.val h)
        rw [List.getElem_append_right (by simp [u]; omega)]
        have hpos : idx - u.length = (idx - i.val - 1) + 1 := by simp [u]; omega
        simp only [hpos, List.getElem_cons_succ, u', List.getElem_ofFn, Function.update_of_ne hne]
        congr 1 <;> (congr 1; apply Fin.ext; dsimp; omega)

private lemma separate_of_onTorus {α : Type} {d : ℝ} {k : ℕ} {K : Fin k → Set Space}
    (hK : OnTorus d k K) (v : Fin k → α) {g : Fin k → Test} (hg : Fits K g) :
    Separate d (Bounds.word v g) := by
  obtain ⟨hcomp, ε, hε, hsep⟩ := hK
  refine ⟨ε, hε, ?_, ?_⟩
  · intro e he
    simp only [Bounds.word, List.mem_ofFn] at he
    obtain ⟨j, rfl⟩ := he
    exact (hcomp j).of_isClosed_subset (isClosed_tsupport _) (hg j)
  · simp only [Bounds.word, List.pairwise_iff_getElem]
    intro a b ha hb hab x hx y hy n
    simp only [List.length_ofFn] at ha hb
    simp only [List.getElem_ofFn] at hx hy
    exact hsep ⟨a, ha⟩ ⟨b, hb⟩ hab x (hg ⟨a, ha⟩ hx) y (hg ⟨b, hb⟩ hy) n

private lemma disjoined_of_inSpace {α : Type} {k : ℕ} {K : Fin k → Set Space}
    (hK : InSpace k K) (v : Fin k → α) {g : Fin k → Test} (hg : Fits K g) :
    Disjoined (Bounds.word v g) := by
  obtain ⟨hcomp, hdisj⟩ := hK
  refine ⟨?_, ?_⟩
  · intro e he
    simp only [Bounds.word, List.mem_ofFn] at he
    obtain ⟨j, rfl⟩ := he
    exact (hcomp j).of_isClosed_subset (isClosed_tsupport _) (hg j)
  · simp only [Bounds.word, List.pairwise_iff_getElem]
    intro a b ha hb hab
    simp only [List.length_ofFn] at ha hb
    simp only [List.getElem_ofFn]
    exact (hdisj ⟨a, ha⟩ ⟨b, hb⟩ hab).mono (hg ⟨a, ha⟩) (hg ⟨b, hb⟩)

private lemma separate_replace_slot {α : Type} {d : ℝ} {u u' : Word α} {a b : α} {f : Test}
    (h : Separate d (u ++ (a, f) :: u')) : Separate d (u ++ (b, f) :: u') := by
  let g : α → Unit := fun _ => ()
  have hmap : ∀ w : Word α, Separate d (w.map fun e => (g e.1, e.2)) ↔ Separate d w := fun w => by
    simp only [Separate, Apart, List.forall_mem_map, List.pairwise_map]
  rw [← hmap] at h ⊢
  simpa [g] using h

private def rawSlotObs {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+}
    {Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ}
    (X : RawArray p N Z) (m n : ℕ) (e : X.R × Test) : Observables (N m n) :=
  ⟨fun U => ∑ x : Lattice (N m n), ((p m / N m n : ℝ) : ℂ)^4 •
    (wrapped (p m) true e.2 (position (p m / N m n) x) • X.Φ m n e.1 x U +
     wrapped (p m) false e.2 (position (p m / N m n) x) •
       X.Φ m n (X.turn (-1, -1) • e.1) x U), by
    have h (z : ℂ) (v : X.R) (x : Lattice (N m n)) :
        Tame fun U => z • X.Φ m n v x U := Tame.map (X.tame m n v x) (z • LinearMap.id)
    exact Tame.sum _ fun x => Tame.map (Tame.add (h _ _ x) (h _ _ x))
      ((((p m / N m n : ℝ) : ℂ)^4) • LinearMap.id)⟩

private lemma rawSlotObs_sub {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+}
    {Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ}
    (X : RawArray p N Z) (m n : ℕ) (a b : X.R) (f : Test) :
    rawSlotObs X m n (a - b, f) = rawSlotObs X m n (a, f) - rawSlotObs X m n (b, f) := by
  apply Subtype.ext
  funext U
  simp only [rawSlotObs, Subalgebra.coe_sub, Pi.sub_apply, smul_sub, map_sub,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [sub_add_sub_comm, smul_sub]

private lemma rawArray_value_sub_slot
    {c : SU2 → ℝ} {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+} {β : ℕ → ℕ → ℝ}
    {Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ}
    (X : RawArray p N Z) (hc : IsCutoff c) (m n : ℕ)
    (u u' : Word X.R) (a b : X.R) (f : Test) :
    X.value c β m n (u ++ (a - b, f) :: u') =
      X.value c β m n (u ++ (a, f) :: u') - X.value c β m n (u ++ (b, f) :: u') := by
  obtain ⟨E, he, _⟩ := linearExpectation (N m n) (β m n) c hc
  have eq (w : Word X.R) : X.value c β m n w = E (w.map (rawSlotObs X m n)).prod := by
    rw [he, RawArray.value]
    congr 1
    funext U
    induction w with
    | nil => rfl
    | cons e w ih => simp only [List.map_cons, List.prod_cons, ih]; rfl
  simp only [eq, List.map_append, List.map_cons, List.prod_append, List.prod_cons,
    rawSlotObs_sub, sub_mul, mul_sub, map_sub]

private lemma cutoff_limit_replace_slot
    {c : SU2 → ℝ} {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+} {β : ℕ → ℕ → ℝ}
    {Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ}
    {X : RawArray p N Z} (hc : IsCutoff c)
    {φ : ℕ → ℕ} {S : ℕ → Word X.R → ℂ} (hS : X.CutoffLimit c β φ S)
    (m : ℕ) (u u' : Word X.R) (a b : X.R) (f : Test)
    (hsep : Separate (p m) (u ++ (a, f) :: u'))
    (hnull : NullAt (p m) (S m) (a - b)) :
    S m (u ++ (a, f) :: u') = S m (u ++ (b, f) :: u') := by
  have h1 := hS m (u ++ (a, f) :: u') hsep
  have h2 := hS m (u ++ (b, f) :: u') (separate_replace_slot hsep)
  have h3 := hS m (u ++ (a - b, f) :: u') (separate_replace_slot hsep)
  have heq : S m (u ++ (a - b, f) :: u') = S m (u ++ (a, f) :: u') - S m (u ++ (b, f) :: u') :=
    tendsto_nhds_unique h3
      ((h1.sub h2).congr fun n => (rawArray_value_sub_slot X hc m (φ n) u u' a b f).symm)
  have hz : S m (u ++ (a - b, f) :: u') = 0 := hnull u u' f (separate_replace_slot hsep)
  exact sub_eq_zero.mp (heq.symm.trans hz)

/-! ## 5. Cutoff-limit passage on bare labels + `NullReference` transfer to ALL labels -/

/-- Passage of `BareCentralDiff` through fixed-period cutoff limits `X.CutoffLimit`
for a bare label `ι b` placed in slot `i` (with arbitrary labels `r` in all other slots). -/
theorem cutoff_limit_bare_centralDiff
    {c : SU2 → ℝ} {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+} {β : ℕ → ℕ → ℝ}
    {Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ}
    {mix : ℕ → ℕ → Bare →ₗ[ℂ] Bare} {X : RawArray p N Z} {ι : Bare →ₗ[ℂ] X.R}
    (hb : IsBare X mix ι) (hD : BareCentralDiff p N mix)
    (hc : IsCutoff c) (hp : ∀ m, 0 < p m)
    (hN : ∀ m, Tendsto (fun n => (N m n : ℝ)) atTop atTop)
    (hperiods : Tendsto p atTop atTop)
    {φ : ℕ → ℕ} {S : ℕ → Word X.R → ℂ}
    (hφ : StrictMono φ) (hS : X.CutoffLimit c β φ S)
    {k : ℕ} (i : Fin k) (μ : Fin 4) (r : Fin k → X.R) (b : Bare) (g : Fin k → Test)
    (hIn : InSpace k (fun j => tsupport (g j))) :
    ∀ᶠ m in atTop,
      S m (word (Function.update r i (ι (hD.D μ b))) g) =
        -S m (word (Function.update r i (ι b))
          (Function.update g i (partialDeriv (EuclideanSpace.single μ 1) (g i)))) := by
  let r' : Fin k → X.R := Function.update r i (ι b)
  let e : Space := EuclideanSpace.single μ (1 : ℝ)
  let U : Set Space := (⋃ j ∈ Finset.univ.erase i, tsupport (g j : Space → ℂ))ᶜ
  have hU : IsOpen U :=
    (Set.Finite.isClosed_biUnion (Finset.finite_toSet _) fun j _ =>
      isClosed_tsupport (g j : Space → ℂ)).isOpen_compl
  have hK₀U : tsupport (g i : Space → ℂ) ⊆ U := by
    intro x hx hmem
    simp only [Set.mem_iUnion] at hmem
    obtain ⟨j, hj, hxj⟩ := hmem
    have hne : j ≠ i := Finset.ne_of_mem_erase hj
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact Set.disjoint_left.mp (hIn.2 j i hlt) hxj hx
    · exact Set.disjoint_left.mp (hIn.2 i j hgt) hx hxj
  obtain ⟨Ki, δ, hKi, hgiKi, hKiU, hδ, hshift⟩ :=
    exists_compact_shift_neighborhood (hIn.1 i) hU hK₀U e
  let K : Fin k → Set Space := Function.update (fun j => tsupport (g j)) i Ki
  have hInK : InSpace k K := by
    refine ⟨fun j => ?_, fun a b' hab => ?_⟩
    · by_cases hj : j = i
      · subst hj; simpa [K] using hKi
      · simp [K, hj, hIn.1 j]
    · by_cases ha : a = i
      · subst ha
        have hb' : b' ≠ a := hab.ne'
        simp only [K, Function.update_self, Function.update_of_ne hb']
        refine Set.disjoint_left.mpr fun x hxi hxb => hKiU hxi ?_
        exact Set.mem_iUnion₂.mpr ⟨b', Finset.mem_erase.mpr ⟨hb', Finset.mem_univ b'⟩, hxb⟩
      · by_cases hb' : b' = i
        · subst hb'
          simp only [K, Function.update_self, Function.update_of_ne ha]
          refine Set.disjoint_right.mpr fun x hxi hxa => hKiU hxi ?_
          exact Set.mem_iUnion₂.mpr ⟨a, Finset.mem_erase.mpr ⟨ha, Finset.mem_univ a⟩, hxa⟩
        · simp only [K, Function.update_of_ne ha, Function.update_of_ne hb']
          exact hIn.2 a b' hab
  have hfits_g : Fits K g := fun j => by
    by_cases hj : j = i
    · subst hj; simpa [K] using hgiKi
    · simp [K, hj]
  have hOnTorus : ∀ᶠ m in atTop, OnTorus (p m) k K :=
    hperiods.eventually (supportNode.2.2 k K hInK)
  filter_upwards [hOnTorus, hD.lat μ b] with m hmT hmLat
  have hmLat' : ∀ᶠ n in atTop, ∀ U : GaugeField (N m (φ n) * 2),
      bareField (N := N m (φ n)) 0 U (mix m (φ n) (hD.D μ b)) =
        ((N m (φ n) / (2 * p m) : ℝ) : ℂ) •
          (OneSite.shift (N m (φ n)) μ
              (fun V => bareField (N := N m (φ n)) 0 V (mix m (φ n) b)) U -
           shiftInv (N m (φ n)) μ
              (fun V => bareField (N := N m (φ n)) 0 V (mix m (φ n) b)) U) :=
    hφ.tendsto_atTop.eventually hmLat
  let T : ℕ → Word X.R → ℂ := fun n => X.value c β m (φ n)
  have hMulti : ∀ᶠ n in atTop, Multi (T n) K :=
    Eventually.of_forall fun n => arrayNode c p N β Z X hc hp m (φ n) k K
  have hPB : PointBound T K := fun v g' hg' => by
    have hlim := hS m (word v g') (separate_of_onTorus hmT v hg')
    exact hlim.norm.isBoundedUnder_le
  obtain ⟨F, hFeq, hFval⟩ := equicontinuous_slot hMulti hPB r' hfits_g i (hInK.1 i).isClosed
  let a : ℕ → ℝ := fun n => p m / (N m (φ n) : ℝ)
  have ha_pos : ∀ n, 0 < a n := fun n => div_pos (hp m) (by positivity)
  have ha_zero : Tendsto a atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((hN m).comp hφ.tendsto_atTop)
  have ha_ne : Tendsto a atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ha_zero
      (Eventually.of_forall fun n => (ha_pos n).ne')
  have hq_lim : Tendsto (fun n => centralDiffQuot e (a n) (g i)) atTop
      (𝓝 (-partialDeriv e (g i))) :=
    (tendsto_centralDiffQuot e (g i)).comp ha_ne
  have hsmall : ∀ᶠ n in atTop, |a n| ≤ δ := by
    have hlt : ∀ᶠ n in atTop, |a n| < δ :=
      ((continuous_abs.tendsto 0).comp ha_zero).eventually (by simpa using gt_mem_nhds hδ)
    exact hlt.mono fun _ h => h.le
  have hsupp_q : ∀ᶠ n in atTop, tsupport (centralDiffQuot e (a n) (g i) : Space → ℂ) ⊆ K i := by
    filter_upwards [hsmall] with n hsm
    have h1 : tsupport (centralDiffQuot e (a n) (g i) : Space → ℂ) ⊆ Ki :=
      tsupport_centralDiffQuot_subset e (a n) (g i)
        (fun y hy => hshift y hy (a n) hsm)
        (fun y hy => by
          simpa [sub_eq_add_neg, neg_smul] using hshift y hy (-(a n)) (by simpa [abs_neg] using hsm))
    simpa [K] using h1
  have hsupp_d : tsupport ((-partialDeriv e (g i) : Test) : Space → ℂ) ⊆ K i := by
    have h1 : tsupport ((-partialDeriv e (g i) : Test) : Space → ℂ) ⊆ Ki :=
      (tsupport_neg _).subset.trans ((tsupport_partialDeriv_subset e (g i)).trans hgiKi)
    simpa [K] using h1
  let u0 : CutoffProof.supported (K i) :=
    ⟨-partialDeriv e (g i), (CutoffProof.mem_supported (hInK.1 i).isClosed _).mpr hsupp_d⟩
  have hdiff_zero : Tendsto (fun n =>
      T n (word r' (Function.update g i (centralDiffQuot e (a n) (g i)))) -
        T n (word r' (Function.update g i (-partialDeriv e (g i))))) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    have hnh := Metric.equicontinuousAt_iff_right.mp (hFeq u0) ε hε
    rw [nhds_subtype_eq_comap, eventually_comap] at hnh
    filter_upwards [hFval, hsupp_q, hq_lim.eventually hnh] with n hFn hqn hdist
    let un : CutoffProof.supported (K i) :=
      ⟨centralDiffQuot e (a n) (g i), (CutoffProof.mem_supported (hInK.1 i).isClosed _).mpr hqn⟩
    rw [dist_zero_right, ← dist_eq_norm, ← hFn un, ← hFn u0, dist_comm]
    exact hdist un rfl n
  obtain ⟨u, u', hsplit⟩ := word_split r g i
  have hT_eq : ∀ᶠ n in atTop,
      T n (word (Function.update r i (ι (hD.D μ b))) g) =
        T n (word r' (Function.update g i (centralDiffQuot e (a n) (g i)))) := by
    filter_upwards [hmLat'] with n hn
    have h1 : word (Function.update r i (ι (hD.D μ b))) g = u ++ (ι (hD.D μ b), g i) :: u' := by
      simpa only [Function.update_eq_self] using hsplit (ι (hD.D μ b)) (g i)
    have h2 : word r' (Function.update g i (centralDiffQuot e (a n) (g i))) =
        u ++ (ι b, centralDiffQuot e (a n) (g i)) :: u' := by
      simpa only [r'] using hsplit (ι b) (centralDiffQuot e (a n) (g i))
    rw [h1, h2]
    exact rawArray_bare_central_difference hb c β m (φ n) (hp m) μ b (hD.D μ b) hn u u' (g i)
  have hlim_lhs : Tendsto (fun n => T n (word (Function.update r i (ι (hD.D μ b))) g))
      atTop (𝓝 (S m (word (Function.update r i (ι (hD.D μ b))) g))) :=
    hS m _ (separate_of_onTorus hmT _ hfits_g)
  have hlim_rhs_neg : Tendsto (fun n => T n (word r' (Function.update g i (-partialDeriv e (g i)))))
      atTop (𝓝 (S m (word r' (Function.update g i (-partialDeriv e (g i)))))) :=
    hS m _ (separate_of_onTorus hmT _ (fits_update hfits_g i hsupp_d))
  have hlim_rhs_pos : Tendsto (fun n => T n (word r' (Function.update g i (partialDeriv e (g i)))))
      atTop (𝓝 (S m (word r' (Function.update g i (partialDeriv e (g i)))))) := by
    have hsupp_pos : tsupport (partialDeriv e (g i) : Space → ℂ) ⊆ K i := by
      have h1 : tsupport (partialDeriv e (g i) : Space → ℂ) ⊆ Ki :=
        (tsupport_partialDeriv_subset e (g i)).trans hgiKi
      simpa [K] using h1
    exact hS m _ (separate_of_onTorus hmT _ (fits_update hfits_g i hsupp_pos))
  have hneg_eq : S m (word r' (Function.update g i (-partialDeriv e (g i)))) =
      -S m (word r' (Function.update g i (partialDeriv e (g i)))) := by
    have hTn : ∀ n, T n (word r' (Function.update g i (-partialDeriv e (g i)))) =
        -T n (word r' (Function.update g i (partialDeriv e (g i)))) := fun n => by
      have hm := arrayNode c p N β Z X hc hp m (φ n) k K
      have hsupp_pos : tsupport (partialDeriv e (g i) : Space → ℂ) ⊆ K i := by
        have h1 : tsupport (partialDeriv e (g i) : Space → ℂ) ⊆ Ki :=
          (tsupport_partialDeriv_subset e (g i)).trans hgiKi
        simpa [K] using h1
      have h0supp : tsupport ((0 : Test) : Space → ℂ) ⊆ K i := by
        rw [FunLike.coe_zero, tsupport_zero]; exact Set.empty_subset _
      have h0 : T n (Bounds.word r' (Function.update g i (0 : Test))) = 0 := by
        have e0 := hm.test r' g hfits_g i 1 0 0 h0supp h0supp
        rw [one_smul, add_zero, one_mul] at e0
        exact add_left_cancel (e0.symm.trans (add_zero _).symm)
      have hlin := hm.test r' g hfits_g i (-1 : ℂ) (partialDeriv e (g i)) 0 hsupp_pos h0supp
      rw [neg_one_smul, add_zero] at hlin
      change T n (Bounds.word r' (Function.update g i (-partialDeriv e (g i)))) =
        -1 * T n (Bounds.word r' (Function.update g i (partialDeriv e (g i)))) +
          T n (Bounds.word r' (Function.update g i (0 : Test))) at hlin
      rw [h0, add_zero, neg_one_mul] at hlin
      exact hlin
    exact tendsto_nhds_unique (hlim_rhs_neg.congr hTn) hlim_rhs_pos.neg
  have hsub_lim : Tendsto (fun n =>
      T n (word (Function.update r i (ι (hD.D μ b))) g) -
        T n (word r' (Function.update g i (-partialDeriv e (g i))))) atTop
      (𝓝 (S m (word (Function.update r i (ι (hD.D μ b))) g) -
        S m (word r' (Function.update g i (-partialDeriv e (g i)))))) :=
    hlim_lhs.sub hlim_rhs_neg
  have hsub_zero : Tendsto (fun n =>
      T n (word (Function.update r i (ι (hD.D μ b))) g) -
        T n (word r' (Function.update g i (-partialDeriv e (g i))))) atTop (𝓝 0) :=
    hdiff_zero.congr' (hT_eq.mono fun _ hn => by dsimp only; rw [← hn])
  have heq := sub_eq_zero.mp (tendsto_nhds_unique hsub_lim hsub_zero)
  rw [heq, hneg_eq]

/-- Transfer from bare labels ONLY to **all** raw labels `r i = X.b u₀ + ι v₀` (including
`Z`-renormalized target fields `X.b u₀`) via `#2419`'s `NullReference X ι c β ref`. -/
theorem cutoff_limit_all_via_nullReference
    {c : SU2 → ℝ} {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+} {β : ℕ → ℕ → ℝ}
    {Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ}
    {mix : ℕ → ℕ → Bare →ₗ[ℂ] Bare} {ref : (Paper.Field → ℂ) →ₗ[ℂ] Bare}
    {X : RawArray p N Z} {ι : Bare →ₗ[ℂ] X.R}
    (hb : IsBare X mix ι) (hnull : NullReference X ι c β ref)
    (hD : BareCentralDiff p N mix)
    (hc : IsCutoff c) (hp : ∀ m, 0 < p m)
    (hN : ∀ m, Tendsto (fun n => (N m n : ℝ)) atTop atTop)
    (hperiods : Tendsto p atTop atTop)
    {φ : ℕ → ℕ} {S : ℕ → Word X.R → ℂ}
    (hφ : StrictMono φ) (hS : X.CutoffLimit c β φ S)
    {k : ℕ} (i : Fin k) (μ : Fin 4) (r : Fin k → X.R) (u₀ : Paper.Field → ℂ) (v₀ : Bare)
    (hr_eq : r i = X.b u₀ + ι v₀) (g : Fin k → Test)
    (hIn : InSpace k (fun j => tsupport (g j))) :
    ∀ᶠ m in atTop,
      S m (word (Function.update r i (ι (hD.D μ (ref u₀ + v₀)))) g) =
        -S m (word r (Function.update g i (partialDeriv (EuclideanSpace.single μ 1) (g i)))) := by
  let b₀ : Bare := ref u₀ + v₀
  have hbare := cutoff_limit_bare_centralDiff hb hD hc hp hN hperiods hφ hS i μ r b₀ g hIn
  have hOnTorus : ∀ᶠ m in atTop, OnTorus (p m) k (fun j => tsupport (g j)) :=
    hperiods.eventually (supportNode.2.2 k _ hIn)
  let dg : Fin k → Test :=
    Function.update g i (partialDeriv (EuclideanSpace.single μ 1) (g i))
  have hfits_dg : Fits (fun j => tsupport (g j)) dg :=
    fits_update (fun _ => Subset.rfl) i (tsupport_partialDeriv_subset _ (g i))
  obtain ⟨w₁, w₂, hsplit⟩ := word_split r dg i
  filter_upwards [hbare, hOnTorus] with m hbm hmT
  have hsep : Separate (p m) (word r dg) := separate_of_onTorus hmT r hfits_dg
  have hw1 : word r dg = w₁ ++ (r i, dg i) :: w₂ := by
    simpa only [Function.update_eq_self] using hsplit (r i) (dg i)
  have hw2 : word (Function.update r i (ι b₀)) dg = w₁ ++ (ι b₀, dg i) :: w₂ := by
    simpa only [Function.update_eq_self] using hsplit (ι b₀) (dg i)
  have hsub_null : NullAt (p m) (S m) (r i - ι b₀) := by
    have heq : r i - ι b₀ = X.b u₀ - ι (ref u₀) := by
      simp only [hr_eq, b₀, map_add, add_sub_add_right_eq_sub]
    rw [heq]
    exact hnull φ S hφ hS m u₀
  have hrep : S m (word r dg) = S m (word (Function.update r i (ι b₀)) dg) := by
    rw [hw1, hw2]
    exact cutoff_limit_replace_slot hc hS m w₁ w₂ (r i) (ι b₀) (dg i) (hw1 ▸ hsep) hsub_null
  rw [hbm, ← hrep]

/-- Passage of `BareCentralDiff` + `NullReference` through `PeriodLimit` and the continuum
quotient `π : X.R →ₗ[ℂ] V` to smeared infinite-volume product words `W'`. -/
theorem period_limit_derivative_of_bareCentralDiff
    {c : SU2 → ℝ} {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+} {β : ℕ → ℕ → ℝ}
    {Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ}
    {mix : ℕ → ℕ → Bare →ₗ[ℂ] Bare} {ref : (Paper.Field → ℂ) →ₗ[ℂ] Bare}
    {X : RawArray p N Z} {ι : Bare →ₗ[ℂ] X.R}
    (hb : IsBare X mix ι) (hnull : NullReference X ι c β ref)
    (hD : BareCentralDiff p N mix)
    (hc : IsCutoff c) (hp : ∀ m, 0 < p m)
    (hN : ∀ m, Tendsto (fun n => (N m n : ℝ)) atTop atTop)
    (hperiods : Tendsto p atTop atTop)
    {φ ψ : ℕ → ℕ} {S : ℕ → Word X.R → ℂ} {W : Word X.R → ℂ}
    (hφ : StrictMono φ) (hψ : StrictMono ψ)
    (hS : X.CutoffLimit c β φ S) (hW : PeriodLimit ψ S W)
    {V : Type} [AddCommGroup V] [Module ℂ V]
    {π : X.R →ₗ[ℂ] V} (honto : Function.Surjective π)
    {d : Fin 4 → V →ₗ[ℂ] V}
    (hbare_proj : ∀ μ (v : Bare), π (ι (hD.D μ v)) = d μ (π (ι v)))
    (href_compat : ∀ μ (u : Paper.Field → ℂ), d μ (π (X.b u)) = d μ (π (ι (ref u))))
    {W' : Word V → ℂ}
    (hlim : ∀ w : Word X.R, Disjoined w → W' (w.map fun e => (π e.1, e.2)) = W w)
    {k : ℕ} (i : Fin k) (μ : Fin 4) (u : Fin k → V) (g : Fin k → Test)
    (hIn : InSpace k (fun j => tsupport (g j))) :
    W' (word (Function.update u i (d μ (u i))) g) =
      -W' (word u (Function.update g i (partialDeriv (EuclideanSpace.single μ 1) (g i)))) := by
  let r : Fin k → X.R := fun j => (honto (u j)).choose
  have hr : ∀ j, π (r j) = u j := fun j => (honto (u j)).choose_spec
  obtain ⟨u₀, v₀, hr_eq⟩ := hb.labels (r i)
  let b₀ : Bare := ref u₀ + v₀
  have hpi_D : π (ι (hD.D μ b₀)) = d μ (u i) := by
    rw [hbare_proj μ b₀, ← hr i, hr_eq]
    simp only [b₀, map_add, href_compat μ u₀]
  have hfits_g : Fits (fun j => tsupport (g j)) g := fun _ => Subset.rfl
  have hfits_dg : Fits (fun j => tsupport (g j))
      (Function.update g i (partialDeriv (EuclideanSpace.single μ 1) (g i))) :=
    fits_update hfits_g i (tsupport_partialDeriv_subset _ (g i))
  have hDisj1 : Disjoined (word (Function.update r i (ι (hD.D μ b₀))) g) :=
    disjoined_of_inSpace hIn _ hfits_g
  have hDisj2 : Disjoined
      (word r (Function.update g i (partialDeriv (EuclideanSpace.single μ 1) (g i)))) :=
    disjoined_of_inSpace hIn _ hfits_dg
  have hSm := cutoff_limit_all_via_nullReference hb hnull hD hc hp hN hperiods hφ hS
    i μ r u₀ v₀ hr_eq g hIn
  have hW1 : Tendsto (fun l => S (ψ l) (word (Function.update r i (ι (hD.D μ b₀))) g))
      atTop (𝓝 (W (word (Function.update r i (ι (hD.D μ b₀))) g))) :=
    hW _ hDisj1
  have hW2 : Tendsto (fun l =>
      -S (ψ l) (word r (Function.update g i (partialDeriv (EuclideanSpace.single μ 1) (g i)))))
      atTop (𝓝 (-W (word r (Function.update g i (partialDeriv (EuclideanSpace.single μ 1) (g i)))))) :=
    (hW _ hDisj2).neg
  have hWeq : W (word (Function.update r i (ι (hD.D μ b₀))) g) =
      -W (word r (Function.update g i (partialDeriv (EuclideanSpace.single μ 1) (g i)))) :=
    tendsto_nhds_unique hW1 (hW2.congr' ((hψ.tendsto_atTop.eventually hSm).mono fun _ h => h.symm))
  have hmap1 : (Bounds.word (Function.update r i (ι (hD.D μ b₀))) g).map (fun e => (π e.1, e.2)) =
      Bounds.word (Function.update u i (d μ (u i))) g := by
    simp only [Bounds.word, List.map_ofFn, Function.comp_def]
    congr 1; funext j
    by_cases hj : j = i
    · subst hj; simp [hpi_D]
    · simp [hj, hr]
  have hmap2 :
      (Bounds.word r (Function.update g i (partialDeriv (EuclideanSpace.single μ 1) (g i)))).map
        (fun e => (π e.1, e.2)) =
      Bounds.word u (Function.update g i (partialDeriv (EuclideanSpace.single μ 1) (g i))) := by
    simp only [Bounds.word, List.map_ofFn, Function.comp_def]
    congr 1; funext j
    simp [hr]
  rw [← hmap1, ← hmap2, hlim _ hDisj1, hlim _ hDisj2, hWeq]

/-! ## 6. From smeared product words to pointwise `Deriv.IsDerivative` -/

private lemma update_eq_add_step {k : ℕ} (y : Fin k → Space) (i : Fin k) (μ : Fin 4) (t : ℝ) :
    Function.update y i (y i + t • EuclideanSpace.single μ 1) = y + t • Deriv.step i μ := by
  funext j
  by_cases hj : j = i
  · subst hj; simp [Deriv.step]
  · simp [Deriv.step, hj]

private theorem value_word_eq {V : Type} [AddCommGroup V] [Module ℂ V]
    (G : Points V) {k : ℕ} (u : Fin k → V) (g : Fin k → Test) :
    value G (Bounds.word u g) = ∫ y : Fin k → Space, (∏ j, g j (y j)) * G k y u := by
  let a : Fin k → V × Test := fun j => (u j, g j)
  suffices ∀ w : Word V, ∀ h : w.length = k, (∀ j, w.get j = a (Fin.cast h j)) →
      value G w = ∫ y : Fin k → Space, (∏ j, (a j).2 (y j)) * G k y (fun j => (a j).1) from
    this _ List.length_ofFn (List.get_ofFn a)
  rintro w rfl he
  unfold value
  rw [show w.get = a from funext he]

private lemma hasLineDerivAt_tensor {k : ℕ} (g : Fin k → Test) (i : Fin k) (μ : Fin 4)
    (y : Fin k → Space) :
    HasLineDerivAt ℝ (Boundary.tensor g : (Fin k → Space) → ℂ)
      (Boundary.tensor (Function.update g i (partialDeriv (EuclideanSpace.single μ 1) (g i))) y)
      y (Deriv.step i μ) := by
  rw [HasLineDerivAt]
  let e : Space := EuclideanSpace.single μ (1 : ℝ)
  let c : ℂ := ∏ j ∈ Finset.univ.erase i, g j (y j)
  have hfun : (fun t : ℝ => (Boundary.tensor g : (Fin k → Space) → ℂ) (y + t • Deriv.step i μ)) =
      fun t : ℝ => g i (y i + t • e) * c := by
    funext t
    rw [Boundary.tensor_apply, ← update_eq_add_step]
    simpa [c] using Boundary.prod_update (fun j (z : Space) => g j z) y i (y i + t • e)
  have hgi : HasDerivAt (fun t : ℝ => g i (y i + t • e)) (partialDeriv e (g i) (y i)) 0 := by
    rw [partialDeriv_apply]
    have hline : HasDerivAt (fun t : ℝ => y i + t • e) e 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add (y i)
    have hfd : HasFDerivAt (g i : Space → ℂ) (fderiv ℝ (g i : Space → ℂ) (y i))
        (y i + (0 : ℝ) • e) := by
      simpa using (((g i).smooth 1).differentiable one_ne_zero (y i)).hasFDerivAt
    exact hfd.comp_hasDerivAt 0 hline
  have hmul : HasDerivAt (fun t : ℝ => g i (y i + t • e) * c)
      (partialDeriv e (g i) (y i) * c) 0 := hgi.mul_const c
  have hval : partialDeriv e (g i) (y i) * c =
      Boundary.tensor (Function.update g i (partialDeriv e (g i))) y := by
    rw [Boundary.tensor_apply]
    symm
    simpa [c] using Boundary.prod_update (fun j (f : Test) => f (y j)) g i (partialDeriv e (g i))
  rw [hfun, ← hval]
  exact hmul

private theorem eq_zero_at_of_product_integral_zero {k : ℕ} {x : Fin k → Space} {r : ℝ}
    (hr : 0 < r) {h : (Fin k → Space) → ℂ}
    (hh : ContinuousOn h (Set.pi Set.univ fun j => Metric.ball (x j) r))
    (hint : ∀ g : Fin k → Test,
      (∀ j, HasCompactSupport (g j : Space → ℂ) ∧ tsupport (g j : Space → ℂ) ⊆ Metric.ball (x j) r) →
      ∫ y : Fin k → Space, (∏ j, g j (y j)) * h y = 0) :
    h x = 0 := by
  by_contra hne
  let U : Set (Fin k → Space) := Set.pi Set.univ fun j => Metric.ball (x j) r
  have hU : IsOpen U := isOpen_set_pi Set.finite_univ fun _ _ => Metric.isOpen_ball
  have hxU : x ∈ U := fun j _ => Metric.mem_ball_self hr
  let c : ℂ := conj (h x)
  have hpos : 0 < (c * h x).re := by
    have hre : (c * h x).re = ‖h x‖ ^ 2 := by
      have hm : c * h x = ((‖h x‖ ^ 2 : ℝ) : ℂ) := by
        simpa [c, Complex.ofReal_pow] using Complex.conj_mul' (h x)
      rw [hm, Complex.ofReal_re]
    rw [hre]
    exact sq_pos_of_pos (norm_pos_iff.mpr hne)
  have hcont_re : ContinuousAt (fun y => (c * h y).re) x :=
    Complex.continuous_re.continuousAt.comp
      (continuousAt_const.mul (hh.continuousAt (hU.mem_nhds hxU)))
  have hnhds : {y | (c * h x).re / 2 < (c * h y).re} ∩ U ∈ 𝓝 x :=
    Filter.inter_mem (hcont_re.eventually (lt_mem_nhds (half_lt_self hpos))) (hU.mem_nhds hxU)
  obtain ⟨R, hR, hball⟩ := Metric.mem_nhds_iff.mp hnhds
  let ρ : ℝ := min (R / 2) (r / 2)
  have hρ : 0 < ρ := lt_min (half_pos hR) (half_pos hr)
  have hρR : ρ < R := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hR)
  have hρr : ρ < r := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hr)
  let χ : ∀ j : Fin k, ContDiffBump (x j) := fun j => ⟨ρ / 2, ρ, half_pos hρ, half_lt_self hρ⟩
  let g : Fin k → Test := fun j =>
    ((χ j).hasCompactSupport.comp_left (g := fun t : ℝ => (t : ℂ)) Complex.ofReal_zero).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp (χ j).contDiff)
  have hg_apply : ∀ j z, g j z = ((χ j z : ℝ) : ℂ) := fun _ _ => rfl
  have hg_supp : ∀ j, HasCompactSupport (g j : Space → ℂ) ∧
      tsupport (g j : Space → ℂ) ⊆ Metric.ball (x j) r := fun j => by
    have hcs : HasCompactSupport (g j : Space → ℂ) :=
      (χ j).hasCompactSupport.comp_left (g := fun t : ℝ => (t : ℂ)) Complex.ofReal_zero
    refine ⟨hcs, ?_⟩
    have hsub : tsupport (g j : Space → ℂ) ⊆ Metric.closedBall (x j) ρ := by
      refine closure_minimal ?_ Metric.isClosed_closedBall
      intro z hz
      by_contra hnot
      have h0 : χ j z = 0 :=
        (χ j).zero_of_le_dist (le_of_not_ge (by simpa [Metric.mem_closedBall] using hnot))
      exact hz (by simp [hg_apply, h0])
    exact hsub.trans (Metric.closedBall_subset_ball hρr)
  have hzero : ∫ y : Fin k → Space, (∏ j, g j (y j)) * h y = 0 := hint g hg_supp
  have hprod_real : ∀ y : Fin k → Space,
      (∏ j, g j (y j)) = (((∏ j, χ j (y j)) : ℝ) : ℂ) := fun y => by
    simp [hg_apply, Complex.ofReal_prod]
  let φ : (Fin k → Space) → ℝ := fun y => (∏ j, χ j (y j)) * (c * h y).re
  have hφ_nonneg : ∀ y, 0 ≤ φ y := fun y => by
    by_cases hy : ∀ j, y j ∈ Metric.closedBall (x j) ρ
    · have hy_ball : y ∈ Metric.ball x R := by
        rw [Metric.mem_ball, dist_pi_lt_iff hR]
        intro j
        exact lt_of_le_of_lt (Metric.mem_closedBall.mp (hy j)) hρR
      have hre_pos : 0 < (c * h y).re := lt_trans (half_pos hpos) (hball hy_ball).1
      exact mul_nonneg (Finset.prod_nonneg fun j _ => (χ j).nonneg) hre_pos.le
    · push Not at hy
      obtain ⟨j, hj⟩ := hy
      have h0 : χ j (y j) = 0 :=
        (χ j).zero_of_le_dist (le_of_not_ge (by simpa [Metric.mem_closedBall] using hj))
      have hp0 : (∏ i, χ i (y i)) = 0 := Finset.prod_eq_zero (Finset.mem_univ j) h0
      simp [φ, hp0]
  have hφ_cont : Continuous φ := by
    rw [continuous_iff_continuousAt]
    intro y
    by_cases hy : y ∈ U
    · exact (continuous_finsetProd _ fun j _ =>
        (χ j).continuous.comp (continuous_apply j)).continuousAt.mul
        (Complex.continuous_re.continuousAt.comp
          (continuousAt_const.mul (hh.continuousAt (hU.mem_nhds hy))))
    · have hnotin : y ∉ Set.pi Set.univ fun j => Metric.closedBall (x j) ρ := fun hm =>
        hy (fun j _ => Metric.closedBall_subset_ball hρr (hm j (Set.mem_univ j)))
      have hopen : (Set.pi Set.univ fun j => Metric.closedBall (x j) ρ)ᶜ ∈ 𝓝 y :=
        (isClosed_set_pi fun _ _ => Metric.isClosed_closedBall).isOpen_compl.mem_nhds hnotin
      have hev : φ =ᶠ[𝓝 y] fun _ => (0 : ℝ) := by
        filter_upwards [hopen] with z hz
        simp only [Set.mem_compl_iff, Set.mem_pi, Set.mem_univ, forall_true_left, not_forall] at hz
        obtain ⟨j, hj⟩ := hz
        have h0 : χ j (z j) = 0 :=
          (χ j).zero_of_le_dist (le_of_not_ge (by simpa [Metric.mem_closedBall] using hj))
        have hp0 : (∏ i, χ i (z i)) = 0 := Finset.prod_eq_zero (Finset.mem_univ j) h0
        simp [φ, hp0]
      exact continuousAt_const.congr hev.symm
  have hφ_cs : HasCompactSupport φ := by
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_univ_pi fun j => isCompact_closedBall (x j) ρ) fun y hy => ?_
    intro j _
    by_contra hnot
    have h0 : χ j (y j) = 0 :=
      (χ j).zero_of_le_dist (le_of_not_ge (by simpa [Metric.mem_closedBall] using hnot))
    have hp0 : (∏ i, χ i (y i)) = 0 := Finset.prod_eq_zero (Finset.mem_univ j) h0
    exact hy (by simp [φ, hp0])
  have hφ_int : Integrable φ := hφ_cont.integrable_of_hasCompactSupport hφ_cs
  have hφ_x : 0 < φ x := by
    have h1 : ∀ j, χ j (x j) = 1 := fun j =>
      (χ j).one_of_mem_closedBall (Metric.mem_closedBall_self (half_pos hρ).le)
    simpa [φ, h1] using hpos
  have hint_pos : 0 < ∫ y, φ y :=
    (integral_pos_iff_support_of_nonneg hφ_nonneg hφ_int).mpr
      (hφ_cont.isOpen_support.measure_pos volume ⟨x, hφ_x.ne'⟩)
  have hint_zero : ∫ y, φ y = 0 := by
    have hC_int : Integrable (fun y : Fin k → Space => c * ((∏ j, g j (y j)) * h y)) := by
      have hC_cont : Continuous (fun y : Fin k → Space => c * ((∏ j, g j (y j)) * h y)) := by
        rw [continuous_iff_continuousAt]
        intro y
        by_cases hy : y ∈ U
        · exact continuousAt_const.mul
            ((continuous_finsetProd _ fun j _ =>
              (g j).continuous.comp (continuous_apply j)).continuousAt.mul
              (hh.continuousAt (hU.mem_nhds hy)))
        · have hnotin : y ∉ Set.pi Set.univ fun j => Metric.closedBall (x j) ρ := fun hm =>
            hy (fun j _ => Metric.closedBall_subset_ball hρr (hm j (Set.mem_univ j)))
          have hopen : (Set.pi Set.univ fun j => Metric.closedBall (x j) ρ)ᶜ ∈ 𝓝 y :=
            (isClosed_set_pi fun _ _ => Metric.isClosed_closedBall).isOpen_compl.mem_nhds hnotin
          have hev : (fun z : Fin k → Space => c * ((∏ j, g j (z j)) * h z)) =ᶠ[𝓝 y] fun _ => 0 := by
            filter_upwards [hopen] with z hz
            simp only [Set.mem_compl_iff, Set.mem_pi, Set.mem_univ, forall_true_left, not_forall] at hz
            obtain ⟨j, hj⟩ := hz
            have h0 : χ j (z j) = 0 :=
              (χ j).zero_of_le_dist (le_of_not_ge (by simpa [Metric.mem_closedBall] using hj))
            have hp0 : (∏ i, g i (z i)) = 0 := by
              rw [hprod_real, Finset.prod_eq_zero (Finset.mem_univ j) h0, Complex.ofReal_zero]
            simp [hp0]
          exact continuousAt_const.congr hev.symm
      have hC_cs : HasCompactSupport (fun y : Fin k → Space => c * ((∏ j, g j (y j)) * h y)) := by
        refine HasCompactSupport.of_support_subset_isCompact
          (isCompact_univ_pi fun j => isCompact_closedBall (x j) ρ) fun y hy => ?_
        intro j _
        by_contra hnot
        have h0 : χ j (y j) = 0 :=
          (χ j).zero_of_le_dist (le_of_not_ge (by simpa [Metric.mem_closedBall] using hnot))
        have hp0 : (∏ i, g i (y i)) = 0 := by
          rw [hprod_real, Finset.prod_eq_zero (Finset.mem_univ j) h0, Complex.ofReal_zero]
        exact hy (by simp [hp0])
      exact hC_cont.integrable_of_hasCompactSupport hC_cs
    have hre_eq : φ = fun y => Complex.reCLM (c * ((∏ j, g j (y j)) * h y)) := by
      funext y
      rw [hprod_real, mul_left_comm, Complex.reCLM_apply, Complex.re_ofReal_mul]
    rw [hre_eq, ContinuousLinearMap.integral_comp_comm Complex.reCLM hC_int,
      integral_const_mul, hzero, mul_zero, map_zero]
  linarith

theorem isDerivative_of_smeared_product_words {V : Type} [AddCommGroup V] [Module ℂ V]
    {W' : Word V → ℂ} {G : Points V} {d : Fin 4 → V →ₗ[ℂ] V}
    (hsmooth : ∀ k u, ContDiffOn ℝ ∞ (fun y => G k y u) {y | Function.Injective y})
    (hval : ∀ w, Disjoined w → W' w = value G w)
    (hsmear : ∀ k (i : Fin k) (μ : Fin 4) (u : Fin k → V) (g : Fin k → Test),
      InSpace k (fun j => tsupport (g j)) →
      W' (word (Function.update u i (d μ (u i))) g) =
        -W' (word u (Function.update g i (partialDeriv (EuclideanSpace.single μ 1) (g i))))) :
    ∀ μ v, Deriv.IsDerivative G μ v (d μ v) := by
  intro μ v k i u x hx
  let u0 : Fin k → V := Function.update u i v
  let u1 : Fin k → V := Function.update u i (d μ v)
  have hu1 : Function.update u0 i (d μ (u0 i)) = u1 := by simp [u0, u1]
  have hr_ex : ∃ r : ℝ, 0 < r ∧ ∀ a b : Fin k, a ≠ b →
      Disjoint (Metric.closedBall (x a) r) (Metric.closedBall (x b) r) := by
    let pairs : Finset (Fin k × Fin k) := Finset.univ.filter fun p => p.1 ≠ p.2
    rcases pairs.eq_empty_or_nonempty with hemp | hne
    · refine ⟨1, one_pos, fun a b hab => ?_⟩
      have hmem : (a, b) ∈ pairs := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩
      rw [hemp] at hmem
      exact False.elim (Finset.notMem_empty _ hmem)
    · let dists := pairs.image fun p => dist (x p.1) (x p.2)
      let dmin : ℝ := dists.min' (hne.image _)
      have hdmin_pos : 0 < dmin := by
        obtain ⟨p, hp, heq⟩ := Finset.mem_image.mp (Finset.min'_mem dists (hne.image _))
        dsimp only [dmin]; rw [← heq]
        exact dist_pos.mpr fun h => (Finset.mem_filter.mp hp).2 (hx h)
      refine ⟨dmin / 3, by positivity, fun a b hab => ?_⟩
      refine Set.disjoint_left.mpr fun z hza hzb => ?_
      have hle : dmin ≤ dist (x a) (x b) :=
        Finset.min'_le _ _ (Finset.mem_image.mpr ⟨(a, b),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩, rfl⟩)
      have htri : dist (x a) (x b) ≤ dist (x a) z + dist z (x b) := dist_triangle _ _ _
      have h1 : dist (x a) z ≤ dmin / 3 := by simpa [dist_comm] using Metric.mem_closedBall.mp hza
      have h2 : dist z (x b) ≤ dmin / 3 := Metric.mem_closedBall.mp hzb
      linarith
  obtain ⟨r, hr, hdisj_balls⟩ := hr_ex
  let U : Set (Fin k → Space) := Set.pi Set.univ fun j => Metric.ball (x j) r
  have hU_open : IsOpen U := isOpen_set_pi Set.finite_univ fun _ _ => Metric.isOpen_ball
  have hU_inj : U ⊆ {y : Fin k → Space | Function.Injective y} := fun y hy a b hab => by
    by_contra hne
    have ha : y a ∈ Metric.closedBall (x a) r :=
      Metric.ball_subset_closedBall (hy a (Set.mem_univ a))
    have hb : y a ∈ Metric.closedBall (x b) r := by
      rw [hab]; exact Metric.ball_subset_closedBall (hy b (Set.mem_univ b))
    exact Set.disjoint_left.mp (hdisj_balls a b hne) ha hb
  have hcd0 : ContDiffOn ℝ 1 (fun y => G k y u0) U :=
    ((hsmooth k u0).of_le (by simp)).mono hU_inj
  have hcont1 : ContinuousOn (fun y => G k y u1) U :=
    (hsmooth k u1).continuousOn.mono hU_inj
  have hfd_cont : ContinuousOn (fun y => fderiv ℝ (fun z => G k z u0) y (Deriv.step i μ)) U := by
    have hfd : ContinuousOn (fderiv ℝ (fun z => G k z u0)) U := fun y hy =>
      ((hcd0.contDiffAt (hU_open.mem_nhds hy)).continuousAt_fderiv one_ne_zero).continuousWithinAt
    exact hfd.clm_apply continuousOn_const
  let Uhalf : Set (Fin k → Space) := Set.pi Set.univ fun j => Metric.ball (x j) (r / 2)
  have hUhalf_sub : Uhalf ⊆ U := fun y hy j hj =>
    Metric.ball_subset_ball (half_le_self hr.le) (hy j hj)
  let χCut : ∀ j : Fin k, ContDiffBump (x j) :=
    fun j => ⟨r / 2, 3 * r / 4, half_pos hr, by linarith⟩
  let gCut : (Fin k → Space) → ℂ := fun y => (∏ j, ((χCut j (y j) : ℝ) : ℂ)) * G k y u0
  have hcut_eq : ∀ y ∈ Uhalf, gCut y = G k y u0 := fun y hy => by
    have h1 : ∀ j, χCut j (y j) = 1 := fun j =>
      (χCut j).one_of_mem_closedBall (Metric.ball_subset_closedBall (hy j (Set.mem_univ j)))
    simp [gCut, h1]
  have hgCut_cd : ContDiff ℝ 1 gCut := by
    rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy : y ∈ U
    · have hprod_cd : ContDiff ℝ 1 (fun z : Fin k → Space => ∏ j, ((χCut j (z j) : ℝ) : ℂ)) :=
        (contDiff_prod fun j _ =>
          (Complex.ofRealCLM.contDiff.comp ((χCut j).contDiff.comp (contDiff_apply ℝ Space j)))).of_le
          (show (1 : WithTop ℕ∞) ≤ ∞ by simp)
      exact hprod_cd.contDiffAt.mul (hcd0.contDiffAt (hU_open.mem_nhds hy))
    · have hnotin : y ∉ Set.pi Set.univ fun j => Metric.closedBall (x j) (3 * r / 4) := fun hm =>
        hy (fun j _ => Metric.closedBall_subset_ball (by linarith) (hm j (Set.mem_univ j)))
      have hopen : (Set.pi Set.univ fun j => Metric.closedBall (x j) (3 * r / 4))ᶜ ∈ 𝓝 y :=
        (isClosed_set_pi fun _ _ => Metric.isClosed_closedBall).isOpen_compl.mem_nhds hnotin
      have hev : gCut =ᶠ[𝓝 y] fun _ => (0 : ℂ) := by
        filter_upwards [hopen] with z hz
        simp only [Set.mem_compl_iff, Set.mem_pi, Set.mem_univ, forall_true_left, not_forall] at hz
        obtain ⟨j, hj⟩ := hz
        have h0 : χCut j (z j) = 0 :=
          (χCut j).zero_of_le_dist (le_of_not_ge (by simpa [Metric.mem_closedBall] using hj))
        have hp0 : (∏ l, ((χCut l (z l) : ℝ) : ℂ)) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ j) (by simp [h0])
        simp [gCut, hp0]
      exact contDiffAt_const.congr_of_eventuallyEq hev
  have hgCut_cs : HasCompactSupport gCut := by
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_univ_pi fun j => isCompact_closedBall (x j) (3 * r / 4)) fun y hy => ?_
    intro j _
    by_contra hnot
    have h0 : χCut j (y j) = 0 :=
      (χCut j).zero_of_le_dist (le_of_not_ge (by simpa [Metric.mem_closedBall] using hnot))
    have hp0 : (∏ l, ((χCut l (y l) : ℝ) : ℂ)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) (by simp [h0])
    exact hy (by simp [gCut, hp0])
  have hdiff_eq : fderiv ℝ (fun z => G k z u0) x (Deriv.step i μ) = G k x u1 := by
    have hzero_at_x : fderiv ℝ (fun z => G k z u0) x (Deriv.step i μ) - G k x u1 = 0 := by
      refine eq_zero_at_of_product_integral_zero (half_pos hr)
        ((hfd_cont.sub hcont1).mono hUhalf_sub) fun g hg => ?_
      have hIn_g : InSpace k (fun j => tsupport (g j)) :=
        ⟨fun j => (hg j).1, fun a b hab =>
          (hdisj_balls a b hab.ne).mono
            ((hg a).2.trans (Metric.ball_subset_closedBall.trans
              (Metric.closedBall_subset_closedBall (half_le_self hr.le))))
            ((hg b).2.trans (Metric.ball_subset_closedBall.trans
              (Metric.closedBall_subset_closedBall (half_le_self hr.le))))⟩
      have hsupp_g : ∀ y, (∏ j, g j (y j)) ≠ 0 → y ∈ Uhalf := fun y hy j _ => by
        have hgj : g j (y j) ≠ 0 := fun h0 => hy (Finset.prod_eq_zero (Finset.mem_univ j) h0)
        exact (hg j).2 (subset_tsupport _ hgj)
      have hsupp_dg : ∀ y,
          (∏ j, (Function.update g i (partialDeriv (EuclideanSpace.single μ 1) (g i))) j (y j)) ≠ 0 →
            y ∈ Uhalf := fun y hy j _ => by
        have hgj : (Function.update g i
            (partialDeriv (EuclideanSpace.single μ 1) (g i))) j (y j) ≠ 0 :=
          fun h0 => hy (Finset.prod_eq_zero (Finset.mem_univ j) h0)
        by_cases hj : j = i
        · subst hj
          simp only [Function.update_self] at hgj
          exact (hg j).2 (tsupport_partialDeriv_subset _ (g j) (subset_tsupport _ hgj))
        · simp only [Function.update_of_ne hj] at hgj
          exact (hg j).2 (subset_tsupport _ hgj)
      have hfd_agree : ∀ y ∈ Uhalf,
          fderiv ℝ gCut y (Deriv.step i μ) = fderiv ℝ (fun z => G k z u0) y (Deriv.step i μ) := by
        intro y hy
        have hUhalf_open : IsOpen Uhalf :=
          isOpen_set_pi Set.finite_univ fun _ _ => Metric.isOpen_ball
        have hev : gCut =ᶠ[𝓝 y] fun z => G k z u0 :=
          Filter.eventually_of_mem (hUhalf_open.mem_nhds hy) hcut_eq
        rw [hev.fderiv_eq]
      have hline_gCut : ∀ y, HasLineDerivAt ℝ gCut (fderiv ℝ gCut y (Deriv.step i μ))
          y (Deriv.step i μ) := fun y => by
        rw [HasLineDerivAt]
        have hline : HasDerivAt (fun t : ℝ => y + t • Deriv.step i μ) (Deriv.step i μ) 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Deriv.step i μ)).const_add y
        have hfd : HasFDerivAt gCut (fderiv ℝ gCut y) (y + (0 : ℝ) • Deriv.step i μ) := by
          simpa using (hgCut_cd.differentiable one_ne_zero y).hasFDerivAt
        exact hfd.comp_hasDerivAt 0 hline
      let dg : Fin k → Test :=
        Function.update g i (partialDeriv (EuclideanSpace.single μ 1) (g i))
      have hint1 : Integrable (fun y => Boundary.tensor dg y * gCut y) :=
        ((Boundary.tensor dg).continuous.mul hgCut_cd.continuous).integrable_of_hasCompactSupport
          hgCut_cs.mul_left
      have hgCut_fd_cs : HasCompactSupport (fun y => fderiv ℝ gCut y (Deriv.step i μ)) :=
        (hgCut_cs.fderiv (𝕜 := ℝ)).comp_left
          (g := fun L : (Fin k → Space) →L[ℝ] ℂ => L (Deriv.step i μ))
          (_root_.zero_apply _)
      have hint2 : Integrable (fun y => Boundary.tensor g y * fderiv ℝ gCut y (Deriv.step i μ)) :=
        ((Boundary.tensor g).continuous.mul
          ((hgCut_cd.continuous_fderiv one_ne_zero).clm_apply continuous_const)).integrable_of_hasCompactSupport
          hgCut_fd_cs.mul_left
      have hint3 : Integrable (fun y => Boundary.tensor g y * gCut y) :=
        ((Boundary.tensor g).continuous.mul hgCut_cd.continuous).integrable_of_hasCompactSupport
          hgCut_cs.mul_left
      have hibp := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
        (μ := (volume : Measure (Fin k → Space))) (B := ContinuousLinearMap.mul ℝ ℂ)
        (f := (Boundary.tensor g : (Fin k → Space) → ℂ))
        (f' := (Boundary.tensor dg : (Fin k → Space) → ℂ))
        (g := gCut) (g' := fun y => fderiv ℝ gCut y (Deriv.step i μ))
        (v := Deriv.step i μ) hint1 hint2 hint3
        (fun y _ => hasLineDerivAt_tensor g i μ y) (fun y _ => hline_gCut y)
      simp only [ContinuousLinearMap.mul_apply'] at hibp
      have hLHS : ∫ y, (∏ j, g j (y j)) * fderiv ℝ (fun z => G k z u0) y (Deriv.step i μ) =
          ∫ y, Boundary.tensor g y * fderiv ℝ gCut y (Deriv.step i μ) := by
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        dsimp only
        rw [Boundary.tensor_apply]
        by_cases hp0 : (∏ j, g j (y j)) = 0
        · simp [hp0]
        · rw [hfd_agree y (hsupp_g y hp0)]
      have hRHS_ibp : ∫ y, Boundary.tensor dg y * gCut y =
          ∫ y, (∏ j, dg j (y j)) * G k y u0 := by
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        dsimp only
        rw [Boundary.tensor_apply]
        by_cases hp0 : (∏ j, dg j (y j)) = 0
        · simp [hp0]
        · rw [hcut_eq y (hsupp_dg y hp0)]
      have hDisj_u1 : Disjoined (Bounds.word u1 g) :=
        disjoined_of_inSpace hIn_g u1 (fun _ => Subset.rfl)
      have hDisj_u0 : Disjoined (Bounds.word u0 dg) :=
        disjoined_of_inSpace hIn_g u0 (fits_update (fun _ => Subset.rfl) i
          (tsupport_partialDeriv_subset _ (g i)))
      have hsmear_int : ∫ y, (∏ j, g j (y j)) * G k y u1 =
          -∫ y, (∏ j, dg j (y j)) * G k y u0 := by
        rw [← value_word_eq G u1 g, ← value_word_eq G u0 dg,
          ← hval _ hDisj_u1, ← hval _ hDisj_u0, ← hu1]
        exact hsmear k i μ u0 g hIn_g
      have hint_g1 : Integrable (fun y : Fin k → Space => (∏ j, g j (y j)) * G k y u1) := by
        have hcont : Continuous (fun y : Fin k → Space => (∏ j, g j (y j)) * G k y u1) := by
          rw [continuous_iff_continuousAt]
          intro y
          by_cases hy : y ∈ U
          · exact (continuous_finsetProd _ fun j _ =>
              (g j).continuous.comp (continuous_apply j)).continuousAt.mul
              (hcont1.continuousAt (hU_open.mem_nhds hy))
          · have hnotin : y ∉ Set.pi Set.univ fun j => tsupport (g j : Space → ℂ) := fun hm =>
              hy (fun j _ => hUhalf_sub (fun l _ => (hg l).2 (hm l (Set.mem_univ l))) j
                (Set.mem_univ j))
            have hopen : (Set.pi Set.univ fun j => tsupport (g j : Space → ℂ))ᶜ ∈ 𝓝 y :=
              (isClosed_set_pi fun _ _ => isClosed_tsupport _).isOpen_compl.mem_nhds hnotin
            have hev : (fun z : Fin k → Space => (∏ j, g j (z j)) * G k z u1) =ᶠ[𝓝 y]
                fun _ => 0 := by
              filter_upwards [hopen] with z hz
              simp only [Set.mem_compl_iff, Set.mem_pi, Set.mem_univ, forall_true_left,
                not_forall] at hz
              obtain ⟨j, hj⟩ := hz
              have h0 : g j (z j) = 0 := image_eq_zero_of_notMem_tsupport hj
              have hp0 : (∏ l, g l (z l)) = 0 := Finset.prod_eq_zero (Finset.mem_univ j) h0
              simp [hp0]
            exact continuousAt_const.congr hev.symm
        have hcs : HasCompactSupport (fun y : Fin k → Space => (∏ j, g j (y j)) * G k y u1) := by
          refine HasCompactSupport.of_support_subset_isCompact
            (isCompact_univ_pi fun j => (hg j).1) fun y hy => ?_
          intro j _
          by_contra hnot
          have h0 : g j (y j) = 0 := image_eq_zero_of_notMem_tsupport hnot
          have hp0 : (∏ l, g l (y l)) = 0 := Finset.prod_eq_zero (Finset.mem_univ j) h0
          exact hy (by simp [hp0])
        exact hcont.integrable_of_hasCompactSupport hcs
      have hint_fd : Integrable (fun y : Fin k → Space =>
          (∏ j, g j (y j)) * fderiv ℝ (fun z => G k z u0) y (Deriv.step i μ)) := by
        refine hint2.congr (Eventually.of_forall fun y => ?_)
        dsimp only
        rw [Boundary.tensor_apply]
        by_cases hp0 : (∏ j, g j (y j)) = 0
        · simp [hp0]
        · rw [hfd_agree y (hsupp_g y hp0)]
      have hsub : ∫ y, (∏ j, g j (y j)) *
            (fderiv ℝ (fun z => G k z u0) y (Deriv.step i μ) - G k y u1) =
          (∫ y, (∏ j, g j (y j)) * fderiv ℝ (fun z => G k z u0) y (Deriv.step i μ)) -
            ∫ y, (∏ j, g j (y j)) * G k y u1 := by
        simp_rw [mul_sub]
        exact integral_sub hint_fd hint_g1
      change ∫ y, (∏ j, g j (y j)) *
        (fderiv ℝ (fun z => G k z u0) y (Deriv.step i μ) - G k y u1) = 0
      rw [hsub, hLHS, hibp, hRHS_ibp, hsmear_int, sub_self]
    exact sub_eq_zero.mp hzero_at_x
  have hdiff_x : DifferentiableAt ℝ (fun z => G k z u0) x :=
    (hcd0.differentiableOn one_ne_zero).differentiableAt
      (hU_open.mem_nhds (fun j _ => Metric.mem_ball_self hr))
  have hfd_x : HasFDerivAt (fun z => G k z u0) (fderiv ℝ (fun z => G k z u0) x)
      (x + (0 : ℝ) • Deriv.step i μ) := by
    simpa using hdiff_x.hasFDerivAt
  have hline : HasDerivAt (fun t : ℝ => x + t • Deriv.step i μ) (Deriv.step i μ) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Deriv.step i μ)).const_add x
  have hfinal := hfd_x.comp_hasDerivAt 0 hline
  rw [hdiff_eq] at hfinal
  simpa [u0, u1, update_eq_add_step, Function.comp_def] using hfinal

/-! ## 7. Master bare-only `LowerLaws.derivative` discharge inside `#2474` -/

/-- Discharges `LowerLaws.derivative` (`∀ μ v, Deriv.IsDerivative (pointsOf W') μ v (d μ v)`)
for **all** continuum labels `v : V` (including `Z`-renormalized target fields) using:
- `BareCentralDiff p N mix` on **bare labels `Bare` ONLY**,
- `#2419`'s `NullReference X ι c β ref` (already a clause of `#2474`'s `ArrayCore`),
- algebraic bare projection `∀ μ v, π (ι (hD.D μ v)) = d μ (π (ι v))` and reference compatibility
  `∀ μ u, d μ (π (X.b u)) = d μ (π (ι (ref u)))`. -/
theorem limitData_derivative_of_bareCentralDiff
    {c : SU2 → ℝ} {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+} {β : ℕ → ℕ → ℝ}
    {Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ}
    {mix : ℕ → ℕ → Bare →ₗ[ℂ] Bare} {ref : (Paper.Field → ℂ) →ₗ[ℂ] Bare}
    {X : RawArray p N Z} {ι : Bare →ₗ[ℂ] X.R}
    (hb : IsBare X mix ι) (hnull : NullReference X ι c β ref)
    (hD : BareCentralDiff p N mix)
    (hcutoff : IsCutoff c) (hperiod : ∀ m, 0 < p m)
    (hperiods : Tendsto p atTop atTop)
    (hcells : ∃ ℓ > 0, ∀ᶠ m in atTop, ∃ H : ℕ, p m = 2 * H * ℓ)
    (hsites : ∀ m, Tendsto (fun n => (N m n : ℝ)) atTop atTop)
    {φ ψ : ℕ → ℕ} {S : ℕ → Word X.R → ℂ} {W : Word X.R → ℂ}
    (hφ : StrictMono φ) (hψ : StrictMono ψ)
    (hS : X.CutoffLimit c β φ S) (hW : PeriodLimit ψ S W)
    (hlawsS : X.Laws S)
    {V : Type} [AddCommGroup V] [Module ℂ V]
    (o : Ops V) (j : (Paper.Field → ℂ) →ₗ[ℂ] V)
    (d : Fin 4 → V →ₗ[ℂ] V)
    (π : X.R →ₗ[ℂ] V) (honto : Function.Surjective π)
    (hkernel : ∀ (g : X.E) r, π r = 0 → π (g • r) = 0)
    (hrot : ∀ A B : SL2, RightAngle A B → ∀ r, π (X.turn (A, B) • r) = o.rot (A, B) (π r))
    (hstar : ∀ r, π (X.θ • r) = o.star (π r))
    (hlabel : ∀ u, π (X.b u) = timed j u)
    (hfaithful : ∀ u, timed j u = 0 → X.b u = 0)
    (W' : Word V → ℂ)
    (hlimit : ∀ w : Word X.R, Disjoined w → W' (w.map fun e => (π e.1, e.2)) = W w)
    (M : Submodule ℂ V) (hmom : MomentumOn W' M) (happrox : Approximated W' M)
    (hbare_proj : ∀ μ (v : Bare), π (ι (hD.D μ v)) = d μ (π (ι v)))
    (href_compat : ∀ μ (u : Paper.Field → ℂ), d μ (π (X.b u)) = d μ (π (ι (ref u)))) :
    ∀ μ v k (i : Fin k) (u : Fin k → V) x, Function.Injective x →
      HasDerivAt (fun t : ℝ => pointsOf W' k
        (Function.update x i (x i + t • EuclideanSpace.single μ 1)) (Function.update u i v))
        (pointsOf W' k x (Function.update u i (d μ v))) 0 := by
  have ss : ∀ v, o.star (o.star v) = v := fun v => by
    obtain ⟨q, rfl⟩ := honto v
    rw [← hstar, ← hstar, smul_smul, X.θ_sq, one_smul]
  have sr : ∀ A B A' B' : SL2, RightAngle A B → TargetReconstruction.IsConj B A' →
      TargetReconstruction.IsConj A B' →
      ∀ v, o.star (o.rot (A, B) v) = o.rot (A', B') (o.star v) := fun A B A' B' h e e' v => by
    obtain ⟨q, rfl⟩ := honto v
    rw [← hrot A B h, ← hstar, ← hstar, ← hrot A' B' (h.swap e e'), smul_smul, smul_smul,
      X.θ_turn A B A' B' h e e']
  let raw : RawFields o (timed j) c (fun m => p (ψ m)) (fun m n => N (ψ m) (φ n))
      (fun m n => β (ψ m) (φ n)) (fun m n => Z (ψ m) (φ n)) :=
    { R := X.R
      E := X.E
      group := X.group
      module := X.module
      mul := X.mul
      finite := X.finite
      action := X.action
      s := X.s
      semilinear := X.semilinear
      π := π
      onto := honto
      kernel := hkernel
      P := X.turn (-1, -1)
      par := hrot _ _ right_neg_one
      Φ := fun m n => X.Φ (ψ m) (φ n)
      tame := fun m n => X.tame (ψ m) (φ n)
      parity := fun m n => X.parity (ψ m) (φ n)
      step := fun m n => X.step (ψ m) (φ n)
      b := X.b
      label := hlabel
      faithful := hfaithful
      stable := X.stable
      target := fun m n => X.target (ψ m) (φ n)
      S := fun m => S (ψ m)
      cutoffs := fun m => hS (ψ m)
      rotation := fun A B hAB =>
        ⟨X.turn (A, B), hrot A B hAB, fun m => hlawsS.rotation (ψ m) A B hAB⟩
      reflection := ⟨X.θ, hstar, fun m => hlawsS.reflection (ψ m)⟩
      many := fun A => by
        obtain ⟨C, K, j', hC⟩ := hlawsS.many A
        exact ⟨C, K, j', hψ.tendsto_atTop.eventually hC⟩ }
  obtain ⟨_, -, F, C, -, -, -, hC, ht, hR, hw⟩ :=
    fieldsFromRaw V o (timed j) c _ _ _ _ ss sr (hperiods.comp hψ.tendsto_atTop)
      (hcells.imp fun ℓ h => ⟨h.1, hψ.tendsto_atTop.eventually h.2⟩) raw
  have hP : PeriodicLaws o (fun m => p (ψ m)) C :=
    periodicLaws_of_parts
      (fun m => firstLaws_of_target targetCutoffs firstFromCutoff o (F m)
        (hperiod (ψ m)) hcutoff ((hsites (ψ m)).comp hφ.tendsto_atTop) (hC m))
      ht hR
  have hl := hw W' fun w h => (hlimit w h).symm ▸ hW w h
  have hL : WordLaws W' C := ⟨hl, momentumFromLower V o W' _ C hP hl M hmom happrox⟩
  obtain ⟨hsmooth, hval⟩ := pointsFromWords V o W' _ C hP hL
  have hsmear : ∀ k (i : Fin k) (μ : Fin 4) (u : Fin k → V) (g : Fin k → Test),
      InSpace k (fun j => tsupport (g j)) →
      W' (word (Function.update u i (d μ (u i))) g) =
        -W' (word u (Function.update g i (partialDeriv (EuclideanSpace.single μ 1) (g i)))) :=
    fun k i μ u g hIn =>
      period_limit_derivative_of_bareCentralDiff hb hnull hD hcutoff hperiod hsites hperiods
        hφ hψ hS hW honto hbare_proj href_compat hlimit i μ u g hIn
  intro μ v
  exact isDerivative_of_smeared_product_words hsmooth hval hsmear μ v

end TargetProductBridge
