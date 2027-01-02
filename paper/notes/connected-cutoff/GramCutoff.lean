import Paper.Step24
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Paper.Identities
import Paper.Transport
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! # Step 05. A compactly supported positive-type plaquette factor

The input is a smooth, nonnegative central bump. Haar autocorrelation
gives a Gram formula for arbitrary finite complex tests. The support radius
at most doubles. The central output extends smoothly to the ambient matrices.
The full Wilson plaquette factor has positive type for every β ≥ 0.
The trace profile is smooth below 2. A smooth extension across 2 remains
necessary for the stronger Paper.IsCutoff predicate on the output.
-/

namespace Paper.ConnectedCutoff
open Filter Matrix Complex MeasureTheory
open scoped ContDiff Matrix.Norms.L2Operator ComplexOrder Topology
noncomputable section

/-- Convolution of b with the function x ↦ b(x⁻¹), using normalized Haar. -/
def haarGram (b : SU2 → ℝ) (g : SU2) : ℝ :=
  ∫ x, b x * b (g⁻¹ * x) ∂haar

variable {b : SU2 → ℝ}

theorem haarGram_translate (b : SU2 → ℝ) (g h : SU2) :
    haarGram b (g⁻¹ * h) = ∫ x, b (g⁻¹ * x) * b (h⁻¹ * x) ∂haar := by
  unfold haarGram
  rw [← integral_mul_left_eq_self (μ:=haar) (fun x => b x * b ((g⁻¹ * h)⁻¹ * x)) g⁻¹]
  simp [mul_assoc]

theorem haarGram_inv (b : SU2 → ℝ) (g : SU2) : haarGram b g⁻¹ = haarGram b g := by
  simpa [haarGram,mul_comm] using haarGram_translate b g 1

theorem haarGram_class (hc : ∀ g k, b (k * g * k⁻¹) = b g) (g k : SU2) :
    haarGram b (k * g * k⁻¹) = haarGram b g := by
  let f := fun x => b x * b ((k*g*k⁻¹)⁻¹ * x)
  change (∫ x, f x ∂haar) = _
  rw [← integral_mul_left_eq_self f k, ← (haar_right k⁻¹).integral_comp
    (MeasurableEquiv.mulRight k⁻¹).measurableEmbedding (fun x => f (k*x))]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only [f]
  rw [← mul_assoc, hc, show (k*g*k⁻¹)⁻¹ * (k*x*k⁻¹) = k * (g⁻¹*x) * k⁻¹ by group, hc]

theorem haarGram_continuous (hb : Continuous b) : Continuous (haarGram b) := by
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn hb.continuousOn
  unfold haarGram
  refine continuous_of_dominated (bound:=fun _ => C*C) (fun g => ?_) (fun g => ?_)
    (integrable_const _) (ae_of_all _ fun x => ?_)
  · exact (hb.mul (hb.comp (continuous_const.mul continuous_id))).aestronglyMeasurable
  · refine ae_of_all _ fun x => ?_
    rw [norm_mul]
    exact mul_le_mul (hC x trivial) (hC _ trivial) (norm_nonneg _)
      ((norm_nonneg _).trans (hC x trivial))
  · exact continuous_const.mul (hb.comp (continuous_id.inv.mul continuous_const))

theorem haarGram_nonneg (hn : ∀ x, 0 ≤ b x) (g : SU2) : 0 ≤ haarGram b g :=
  integral_nonneg fun x => mul_nonneg (hn x) (hn _)

theorem haarGram_one (hb : Continuous b) (h1 : b 1 ≠ 0) : 0 < haarGram b 1 := by
  simp only [haarGram, inv_one, one_mul]
  exact (hb.mul hb).integral_pos_of_hasCompactSupport_nonneg_nonzero
    (HasCompactSupport.of_compactSpace _) (fun x => mul_self_nonneg _) (mul_ne_zero h1 h1)

/-- If the two translated bumps overlap then their centers are at
distance at most twice the original support radius. -/
theorem haarGram_small {r : ℝ} (hs : ∀ x, b x ≠ 0 → size x ≤ r) (g : SU2)
    (hg : haarGram b g ≠ 0) : size g ≤ 2*r := by
  by_contra! h
  apply hg
  have hz (x : SU2) : b x * b (g⁻¹*x) = 0 := by
    by_contra hn
    have hle := size_mul x (g⁻¹*x)⁻¹
    rw [size_inv, show x * (g⁻¹*x)⁻¹ = g by group] at hle
    linarith [hs x (left_ne_zero_of_mul hn),hs _ (right_ne_zero_of_mul hn)]
  simp only [haarGram,hz,integral_zero]

/-- Exact Gram identity for every finite family of translates, including
repeated group elements. The integral on the right is real. -/
theorem haarGram_identity (hb : Continuous b) {ι : Type*} [Fintype ι]
    (g : ι → SU2) (v : ι → ℂ) :
    (∑ i, ∑ j, star (v i) * v j * (haarGram b ((g i)⁻¹ * g j) : ℂ)) =
      ((∫ x, ‖∑ i, v i * (b ((g i)⁻¹ * x) : ℂ)‖^2 ∂haar : ℝ) : ℂ) := by
  let t := fun (i : ι) (x : SU2) => b ((g i)⁻¹ * x)
  let f := fun (i j : ι) (x : SU2) => star (v i) * v j * ((t i x * t j x : ℝ) : ℂ)
  have ct (i) : Continuous (t i) := hb.comp (continuous_const.mul continuous_id)
  have cf (i j) : Continuous (f i j) :=
    continuous_const.mul (Complex.continuous_ofReal.comp ((ct i).mul (ct j)))
  have hsum (x : SU2) : ((‖∑ i, v i * (t i x : ℂ)‖^2 : ℝ) : ℂ) =
      ∑ i, ∑ j, f i j x := by
    rw [Complex.ofReal_pow, ← Complex.conj_mul', map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [f, Complex.star_def, map_mul, Complex.conj_ofReal, Complex.ofReal_mul]
    ring
  rw [← integral_complex_ofReal]
  change _ = ∫ x, ((‖∑ i, v i * (t i x : ℂ)‖^2 : ℝ) : ℂ) ∂haar
  simp_rw [hsum]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum]
    · refine Finset.sum_congr rfl fun j _ => ?_
      simp only [f,integral_const_mul,integral_complex_ofReal,t,haarGram_translate]
    · exact fun j _ => (cf i j).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  · exact fun i _ => (continuous_finsetSum _ fun j _ => cf i j).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

theorem haarGram_positive_type (hb : Continuous b) {ι : Type*} [Fintype ι]
    (g : ι → SU2) (v : ι → ℂ) :
    0 ≤ ∑ i, ∑ j, star (v i) * v j * (haarGram b ((g i)⁻¹ * g j) : ℂ) := by
  rw [haarGram_identity hb, Complex.le_def]
  simp only [Complex.ofReal_re,Complex.zero_re,Complex.ofReal_im,Complex.zero_im,and_true]
  exact integral_nonneg fun x => sq_nonneg _

private theorem smooth_haar_average {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] (u : SU2 → E) (hu : Continuous u)
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E × E → F) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun y => ∫ x, f (y,u x) ∂haar) := by
  rw [contDiff_infty]
  intro n
  induction n generalizing F with
  | _ =>
    let d := fun p => (fderiv ℝ f p).comp (ContinuousLinearMap.inl ℝ E E)
    have hd : ContDiff ℝ ∞ d :=
      (hf.fderiv_right (m:=∞) (by simp)).clm_comp contDiff_const
    have deriv (y : E) : HasFDerivAt (fun z => ∫ x, f (z,u x) ∂haar) (∫ x, d (y,u x) ∂haar) y := by
      have hcf (z : E) : Continuous (fun x => f (z,u x)) :=
        hf.continuous.comp (continuous_const.prodMk hu)
      have hcd (z : E) : Continuous (fun x => d (z,u x)) :=
        hd.continuous.comp (continuous_const.prodMk hu)
      obtain ⟨C,hC⟩ := ((isCompact_closedBall y 1).prod
        (isCompact_univ.image hu)).exists_bound_of_continuousOn hd.continuous.continuousOn
      refine hasFDerivAt_integral_of_dominated_of_fderiv_le
        (F:=fun z x => f (z,u x)) (F':=fun z x => d (z,u x)) (bound:=fun _ => C)
        (Metric.closedBall_mem_nhds _ one_pos)
        (Eventually.of_forall fun z => (hcf z).aestronglyMeasurable)
        ((hcf y).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (hcd y).aestronglyMeasurable
        (ae_of_all _ fun x z hz => hC _ ⟨hz,⟨x,trivial,rfl⟩⟩)
        (integrable_const _) (ae_of_all _ fun x z _ => ?_)
      exact ((hf.differentiable (by simp) _).hasFDerivAt).comp z
        ((hasFDerivAt_id z).prodMk (hasFDerivAt_const (u x) z))
    have hdf : Differentiable ℝ (fun z => ∫ x, f (z,u x) ∂haar) :=
      fun y => (deriv y).differentiableAt
    first
    | exact contDiff_zero.mpr hdf.continuous
    | rw [Nat.cast_succ,contDiff_succ_iff_fderiv,funext fun y => (deriv y).fderiv]
      rename_i k ih _ _
      exact ⟨hdf, by simp, ih d hd⟩

/-- Smoothness as a function of the ambient matrix entries. Inversion
symmetry lets the integrand use multiplication of matrices only. -/
theorem haarGram_smooth_matrix (hb : IsCutoff b) :
    ∃ H : Matrix (Fin 2) (Fin 2) ℂ → ℝ, ContDiff ℝ ∞ H ∧ ∀ g : SU2, haarGram b g = H g.val := by
  obtain ⟨k,hk,h⟩ := hb.smooth
  let t := fun M : Matrix (Fin 2) (Fin 2) ℂ => k (trace M).re
  have ht : ContDiff ℝ ∞ t :=
    hk.comp (Complex.reCLM.contDiff.comp
      (LinearMap.toContinuousLinearMap (traceLinearMap (Fin 2) ℝ ℂ)).contDiff)
  let f := fun p : Matrix (Fin 2) (Fin 2) ℂ × Matrix (Fin 2) (Fin 2) ℂ =>
    t p.2 * t (p.1*p.2)
  have hf : ContDiff ℝ ∞ f :=
    (ht.comp contDiff_snd).mul (ht.comp (contDiff_fst.mul contDiff_snd))
  refine ⟨_,smooth_haar_average (fun x => x.val) continuous_subtype_val f hf,fun g => ?_⟩
  rw [← haarGram_inv b g]
  simp only [haarGram,inv_inv,h]
  rfl

private lemma trace_real (g : SU2) : ((trace g.val).re : ℂ) = trace g.val := by
  rw [trace_fin_two, (quaternion_su g).1, Complex.star_def, Complex.add_conj,Complex.ofReal_re]

private lemma trace_gram (g h : SU2) : ((trace (g⁻¹*h).val).re : ℂ) =
    ∑ z : Fin 2 × Fin 2, star (g.val z.1 z.2) * h.val z.1 z.2 := by
  rw [trace_real, Fintype.sum_prod_type]
  change trace (star g.val * h.val) = _
  simp only [trace, diag_apply, Matrix.mul_apply, Matrix.star_apply]
  rw [Finset.sum_comm]

private lemma trace_times_positive {ι : Type*} [Fintype ι] (g : ι → SU2)
    (c : SU2 → ℝ)
    (hc : ∀ v : ι → ℂ, 0 ≤ ∑ i, ∑ j, star (v i) * v j * (c ((g i)⁻¹ * g j) : ℂ))
    (v : ι → ℂ) :
    0 ≤ ∑ i, ∑ j, star (v i) * v j *
      (((trace ((g i)⁻¹ * g j).val).re * c ((g i)⁻¹ * g j) : ℝ) : ℂ) := by
  let w := fun (z : Fin 2 × Fin 2) i => v i * (g i).val z.1 z.2
  refine le_trans (Finset.sum_nonneg (s:=Finset.univ) fun z _ => hc (w z)) (le_of_eq ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.ofReal_mul, trace_gram, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  simp only [w,star_mul]
  ring

/-- Positive type survives multiplying by the actual Wilson exponential
for every nonnegative inverse coupling. -/
theorem haarGram_wilson {b : SU2 → ℝ} (hb : Continuous b)
    {β : ℝ} (hβ : 0 ≤ β) {ι : Type*} [Fintype ι] (g : ι → SU2) (v : ι → ℂ) :
    0 ≤ ∑ i, ∑ j, star (v i) * v j *
      ((Real.exp (β/2 * (trace ((g i)⁻¹ * g j).val).re) *
        haarGram b ((g i)⁻¹ * g j) : ℝ) : ℂ) := by
  have hpow (n : ℕ) (w : ι → ℂ) :
      0 ≤ ∑ i, ∑ j, star (w i) * w j *
        (((trace ((g i)⁻¹ * g j).val).re ^ n * haarGram b ((g i)⁻¹ * g j) : ℝ) : ℂ) := by
    induction n generalizing w with
    | zero => simpa using haarGram_positive_type hb g w
    | succ n ih =>
      simp only [pow_succ', mul_assoc]
      simpa only [mul_assoc] using
        trace_times_positive g (fun x => (trace x.val).re ^ n * haarGram b x) ih w
  let w := fun i j n => star (v i) * v j *
    ((((β/2 * (trace ((g i)⁻¹ * g j).val).re)^n / (n.factorial : ℝ)) *
      haarGram b ((g i)⁻¹ * g j) : ℝ) : ℂ)
  have hs (i j : ι) : HasSum (w i j) (star (v i) * v j *
      ((Real.exp (β/2 * (trace ((g i)⁻¹ * g j).val).re) *
        haarGram b ((g i)⁻¹ * g j) : ℝ) : ℂ)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact (Complex.hasSum_ofReal.mpr
      ((NormedSpace.expSeries_div_hasSum_exp
        (β/2 * (trace ((g i)⁻¹ * g j).val).re)).mul_right
          (haarGram b ((g i)⁻¹ * g j)))).mul_left (star (v i) * v j)
  have hs' := hasSum_sum (s:=Finset.univ) fun (i : ι) _ =>
    hasSum_sum (s:=Finset.univ) fun (j : ι) _ => hs i j
  refine HasSum.nonneg (fun n => ?_) hs'
  have hpos : 0 ≤ (((β/2)^n / (n.factorial:ℝ) : ℝ) : ℂ) := by
    rw [Complex.nonneg_iff,Complex.ofReal_re,Complex.ofReal_im]
    exact ⟨by positivity,rfl⟩
  refine (mul_nonneg hpos (hpow n v)).trans (le_of_eq ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [w,Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_pow,mul_pow]
  ring

private lemma inverse_add (g : SU2) :
    (g⁻¹).val + g.val = ((trace g.val).re : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [trace_real]
  change star g.val + g.val = _
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.star_apply,trace_fin_two,
    (quaternion_su g).1,(quaternion_su g).2,add_comm]

/-- For SU(2), trace determines the Haar Gram value. The quaternion
1 - hg intertwines g and h. If this quaternion vanishes then h = g⁻¹. -/
theorem haarGram_eq_of_trace {b : SU2 → ℝ} (hb : IsCutoff b) (g h : SU2)
    (he : (trace g.val).re = (trace h.val).re) : haarGram b g = haarGram b h := by
  let A := (1 : Matrix (Fin 2) (Fin 2) ℂ) - (h*g).val
  by_cases hz : A = 0
  · have e : 1 = h*g := Subtype.ext (sub_eq_zero.mp hz)
    have eh : h = g⁻¹ := eq_inv_of_mul_eq_one_left e.symm
    rw [eh,haarGram_inv]
  have hq : Quaternion' A := by
    have q := quaternion_su (h*g)
    change Quaternion' (h.val * g.val) at q
    constructor <;> simp [A,q.1,q.2]
  obtain ⟨r,hr,k,hk⟩ := quaternion_polar _ hq hz
  have hl : A * g.val = h.val * A := by
    have q : (g⁻¹).val + g.val = (h⁻¹).val + h.val := by rw [inverse_add,inverse_add,he]
    have e := congrArg (fun X => h.val * X * g.val) q
    have hg : (g⁻¹).val * g.val = 1 := congrArg Subtype.val (inv_mul_cancel g)
    have hh : h.val * (h⁻¹).val = 1 := congrArg Subtype.val (mul_inv_cancel h)
    rw [mul_add,add_mul,mul_assoc _ (g⁻¹).val,hg,mul_one,mul_add,hh,add_mul,one_mul] at e
    change (1-h.val*g.val)*g.val = h.val*(1-h.val*g.val)
    rw [sub_mul,one_mul,mul_sub,mul_one,← mul_assoc]
    exact sub_eq_sub_iff_add_eq_add.mpr e.symm
  rw [hk,smul_mul_assoc,mul_smul_comm] at hl
  have hkg : k*g = h*k := Subtype.ext
    (smul_right_injective _ (Complex.ofReal_ne_zero.mpr hr.ne') hl)
  rw [← haarGram_class hb.classFunction g k,hkg,mul_inv_cancel_right]

private def plane (t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (t/2) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
    Real.sqrt (1 - (t/2)^2) • !![(0 : ℂ), 1; -1, 0]

private lemma plane_matrix (t : ℝ) : plane t =
    !![((t/2 : ℝ) : ℂ), (Real.sqrt (1 - (t/2)^2) : ℂ);
      -(Real.sqrt (1 - (t/2)^2) : ℂ), ((t/2 : ℝ) : ℂ)] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [plane,Complex.real_smul]

private lemma plane_su (t : ℝ) (ht : |t| ≤ 2) : plane t ∈ SU2 := by
  have a := abs_le.mp ht
  have e : ((t/2 : ℝ) : ℂ)^2 + (Real.sqrt (1 - (t/2)^2) : ℂ)^2 = 1 := by
    exact_mod_cast (show (t/2)^2 + Real.sqrt (1 - (t/2)^2)^2 = 1 by
      rw [Real.sq_sqrt (by nlinarith [a.1,a.2])]
      ring)
  rw [plane_matrix,mem_specialUnitaryGroup_iff,mem_unitaryGroup_iff]
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply,Fin.sum_univ_two,star_apply] <;>
      simp [-Complex.ofReal_div] <;> first | linear_combination e | ring
  · rw [det_fin_two]
    simp only [Matrix.cons_val_zero,Matrix.cons_val_one,of_apply]
    linear_combination e

private lemma trace_bound (g : SU2) : |(trace g.val).re| ≤ 2 := by
  have h : ∀ i, ‖g.val i i‖ ≤ 1 := fun i =>
    entry_norm_bound_of_unitary (mem_specialUnitaryGroup_iff.mp g.property).1 i i
  rw [trace_fin_two]
  exact (Complex.abs_re_le_norm _).trans ((norm_add_le _ _).trans (by linarith [h 0,h 1]))

/-- A continuous profile in the real trace variable, smooth on (-2,2). -/
theorem haarGram_trace_profile {b : SU2 → ℝ} (hb : IsCutoff b) :
    ∃ f : ℝ → ℝ, Continuous f ∧ ContDiffOn ℝ ∞ f (Set.Ioo (-2) 2) ∧
      ∀ g, haarGram b g = f (trace g.val).re := by
  obtain ⟨H,hH,h⟩ := haarGram_smooth_matrix hb
  refine ⟨H ∘ plane, hH.continuous.comp (by unfold plane; fun_prop), ?_, fun g => ?_⟩
  · refine hH.comp_contDiffOn ?_
    have ht : ContDiffOn ℝ ∞ (fun t : ℝ => t/2) (Set.Ioo (-2) 2) :=
      (contDiff_id.div_const _).contDiffOn
    exact (ht.smul contDiffOn_const).add
      (((contDiffOn_const.sub (ht.pow 2)).sqrt (fun x hx => by
        dsimp; nlinarith [hx.1,hx.2])).smul contDiffOn_const)
  · let k : SU2 := ⟨_,plane_su _ (trace_bound g)⟩
    have e : (trace g.val).re = (trace k.val).re := by
      unfold k
      dsimp only
      rw [plane_matrix,trace_fin_two]
      simp
    rw [haarGram_eq_of_trace hb g k e,h]
    rfl

private lemma low_trace_zero {b : SU2 → ℝ} (hb : IsCutoff b) (g : SU2)
    (hg : (trace g.val).re ≤ 0) : haarGram b g = 0 := by
  by_contra hn
  have h := haarGram_small (r:=1/1000) hb.small g hn
  have e : size g ^ 2 = |2-(trace g.val).re| := size_trace g
  rw [abs_of_nonneg (by linarith)] at e
  have h0 : 0 ≤ size g := norm_nonneg _
  nlinarith

/-- Only extension across the upper trace endpoint is required. -/
theorem haarGram_trace_endpoint {b : SU2 → ℝ} (hb : IsCutoff b)
    (hs : ∀ g, b g ≠ 0 → size g ≤ 1/2000) :
    ∃ f : ℝ → ℝ, Continuous f ∧ ContDiffOn ℝ ∞ f (Set.Iio 2) ∧
      (∀ g, haarGram b g = f (trace g.val).re) ∧
      (IsCutoff (haarGram b) ↔ ∃ F : ℝ → ℝ,
        ContDiff ℝ ∞ F ∧ F =ᶠ[𝓝[≤] (2:ℝ)] f) := by
  obtain ⟨k,hk,hd,h⟩ := haarGram_trace_profile hb
  let f := fun t => if t < (0:ℝ) then 0 else k t
  have hm (t : ℝ) (ht : 0 ≤ t) : f =ᶠ[𝓝 t] k := by
    filter_upwards [lt_mem_nhds (show -1 < t by linarith)] with s hs'
    change -1 < s at hs'
    unfold f
    split_ifs with hneg
    · let g : SU2 := ⟨_,plane_su s (abs_le.mpr ⟨by linarith, by linarith⟩)⟩
      have eg : (trace g.val).re = s := by
        unfold g
        dsimp only
        rw [plane_matrix,trace_fin_two]
        simp
      rw [← eg,← h,low_trace_zero hb g (by rw [eg]; exact hneg.le)]
    · rfl
  have hl (t : ℝ) (ht : t < 0) : f =ᶠ[𝓝 t] (fun _ => 0) := by
    filter_upwards [gt_mem_nhds ht] with s hs'
    exact if_pos hs'
  have hf (g : SU2) : haarGram b g = f (trace g.val).re := by
    unfold f
    split_ifs with hneg
    · exact low_trace_zero hb g hneg.le
    · exact h g
  have hdf (t : ℝ) (ht : t < 2) : ContDiffAt ℝ ∞ f t := by
    rcases lt_or_ge t 0 with hneg|hn
    · exact contDiffAt_const.congr_of_eventuallyEq (hl t hneg)
    · exact (hd.contDiffAt (isOpen_Ioo.mem_nhds ⟨by linarith,ht⟩)).congr_of_eventuallyEq (hm t hn)
  refine ⟨f,continuous_iff_continuousAt.mpr fun t => ?_,
    fun t ht => (hdf t ht).contDiffWithinAt,hf,?_⟩
  · rcases lt_or_ge t 0 with hneg|hn
    · exact continuousAt_const.congr (hl t hneg).symm
    · exact hk.continuousAt.congr (hm t hn).symm
  · constructor
    · intro hc
      obtain ⟨F,hF,hg⟩ := hc.smooth
      refine ⟨F,hF,?_⟩
      rw [EventuallyEq, eventually_nhdsWithin_iff]
      filter_upwards [lt_mem_nhds (show (-1:ℝ) < 2 by norm_num)] with t ht ht'
      change -1 < t at ht
      change t ≤ 2 at ht'
      let g : SU2 := ⟨_,plane_su t (abs_le.mpr ⟨by linarith,ht'⟩)⟩
      have eg : (trace g.val).re = t := by
        unfold g
        dsimp only
        rw [plane_matrix,trace_fin_two]
        simp
      rw [← eg,← hg,← hf]
    · rintro ⟨F,hF,he⟩
      refine ⟨⟨fun t => if t ≤ 2 then f t else F t,?_,fun g => ?_⟩,
        haarGram_nonneg hb.nonneg,haarGram_one hb.continuous hb.one.ne',
        fun g hg => (haarGram_small hs g hg).trans (by norm_num)⟩
      · rw [contDiff_iff_contDiffAt]
        intro t
        rcases lt_trichotomy t 2 with hlt|rfl|hgt
        · refine (hdf t hlt).congr_of_eventuallyEq ?_
          filter_upwards [gt_mem_nhds hlt] with s hs'
          exact if_pos (le_of_lt hs')
        · refine hF.contDiffAt.congr_of_eventuallyEq ?_
          rw [EventuallyEq, eventually_nhdsWithin_iff] at he
          filter_upwards [he] with s hs'
          split_ifs with hs''
          · exact (hs' hs'').symm
          · rfl
        · refine hF.contDiffAt.congr_of_eventuallyEq ?_
          filter_upwards [lt_mem_nhds hgt] with s hs'
          exact if_neg (not_le_of_gt hs')
      · exact (hf g).trans (if_pos (abs_le.mp (trace_bound g)).2).symm

/-- The trace bump of the physical plaquette construction. -/
def physicalBump (δ : ℝ) (g : SU2) : ℝ :=
  expNegInvGlue (((trace g.val).re / 2 - 1 + δ^2 / 8) / (δ^2 / 8))

theorem physicalBump_cutoff {δ : ℝ} (hδ : 0 < δ) (hs : δ ≤ 1/1000) :
    IsCutoff (physicalBump δ) ∧ (∀ g, physicalBump δ g ≠ 0 → size g ≤ δ/2) := by
  have hsmall (g) (hg : physicalBump δ g ≠ 0) : size g ≤ δ/2 := by
    have h : 0 < ((trace g.val).re / 2 - 1 + δ^2 / 8) / (δ^2 / 8) :=
      lt_of_not_ge fun hn => hg (expNegInvGlue.zero_of_nonpos hn)
    have hp := (lt_div_iff₀ (by positivity)).mp h
    have htr := (abs_le.mp (trace_bound g)).2
    have e : size g ^ 2 = |2-(trace g.val).re| := size_trace g
    rw [abs_of_nonneg (by linarith)] at e
    nlinarith
  refine ⟨⟨⟨fun t => expNegInvGlue ((t / 2 - 1 + δ^2 / 8) / (δ^2 / 8)),?_,fun _ => rfl⟩,
    fun _ => expNegInvGlue.nonneg _,?_,fun g hg => (hsmall g hg).trans (by linarith)⟩,hsmall⟩
  · exact (expNegInvGlue.contDiff (n:=⊤)).comp
      ((((contDiff_id.div_const _).sub contDiff_const).add contDiff_const).div_const _)
  · apply expNegInvGlue.pos_of_pos
    change 0 < ((trace (1 : Matrix (Fin 2) (Fin 2) ℂ)).re / 2 - 1 + δ^2 / 8) / (δ^2 / 8)
    rw [trace_one]
    norm_num
    positivity

/-- Divide the bump by its positive Haar L² norm before autocorrelation. -/
def unitBump (δ : ℝ) (g : SU2) : ℝ :=
  physicalBump δ g / Real.sqrt (haarGram (physicalBump δ) 1)

theorem unitBump_gram {δ : ℝ} (hδ : 0 < δ) (hs : δ ≤ 1/1000) (g : SU2) :
    haarGram (unitBump δ) g =
      haarGram (physicalBump δ) g / haarGram (physicalBump δ) 1 := by
  have hb := (physicalBump_cutoff hδ hs).1
  have hp := haarGram_one hb.continuous hb.one.ne'
  unfold haarGram
  rw [← integral_div]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only [unitBump]
  rw [div_mul_div_comm,Real.mul_self_sqrt hp.le]
  rfl

theorem unitBump_cutoff {δ : ℝ} (hδ : 0 < δ) (hs : δ ≤ 1/1000) :
    IsCutoff (unitBump δ) ∧ (∀ g, unitBump δ g ≠ 0 → size g ≤ δ/2) ∧
    haarGram (unitBump δ) 1 = 1 := by
  obtain ⟨hb,hsmall⟩ := physicalBump_cutoff hδ hs
  have hp := haarGram_one hb.continuous hb.one.ne'
  have hd := Real.sqrt_pos.mpr hp
  have hn (g) (hg : unitBump δ g ≠ 0) : physicalBump δ g ≠ 0 :=
    fun h => hg (by simp [unitBump,h])
  refine ⟨⟨?_,fun g => div_nonneg (hb.nonneg g) hd.le,div_pos hb.one hd,
    fun g hg => hb.small g (hn g hg)⟩,fun g hg => hsmall g (hn g hg),?_⟩
  · obtain ⟨k,hk,he⟩ := hb.smooth
    exact ⟨_,hk.div_const (Real.sqrt (haarGram (physicalBump δ) 1)),
      fun g => by simp only [unitBump,he g]⟩
  · rw [unitBump_gram hδ hs,div_self hp.ne']

/-- A single smooth trace bump supplies a positive-type, continuous, central
plaquette factor at any prescribed admissible radius. -/
theorem haarGram_exists {δ : ℝ} (hδ : 0 < δ) (hs : δ ≤ 1/1000) :
    ∃ b : SU2 → ℝ, IsCutoff b ∧ (∀ g, b g ≠ 0 → size g ≤ δ/2) ∧
      Continuous (haarGram b) ∧
      (∃ H : Matrix (Fin 2) (Fin 2) ℂ → ℝ, ContDiff ℝ ∞ H ∧ ∀ g : SU2, haarGram b g = H g.val) ∧
      (∀ g k, haarGram b (k*g*k⁻¹) = haarGram b g) ∧
      (∀ g, 0 ≤ haarGram b g) ∧ 0 < haarGram b 1 ∧ haarGram b 1 = 1 ∧
      (∀ g, haarGram b g ≠ 0 → size g ≤ δ) ∧
      (∀ (m : ℕ) (g : Fin m → SU2) (v : Fin m → ℂ),
        0 ≤ ∑ i, ∑ j, star (v i) * v j * (haarGram b ((g i)⁻¹ * g j) : ℂ)) ∧
      (∀ (β : ℝ), 0 ≤ β → ∀ (m : ℕ) (g : Fin m → SU2) (v : Fin m → ℂ),
        0 ≤ ∑ i, ∑ j, star (v i) * v j *
          ((Real.exp (β/2 * (trace ((g i)⁻¹ * g j).val).re) *
            haarGram b ((g i)⁻¹ * g j) : ℝ) : ℂ)) ∧
      (∃ f : ℝ → ℝ, Continuous f ∧ ContDiffOn ℝ ∞ f (Set.Iio 2) ∧
        (∀ g, haarGram b g = f (trace g.val).re) ∧
        (IsCutoff (haarGram b) ↔ ∃ F : ℝ → ℝ,
          ContDiff ℝ ∞ F ∧ F =ᶠ[𝓝[≤] (2:ℝ)] f)) := by
  let b := unitBump δ
  obtain ⟨hb,hsmall,hnorm⟩ := unitBump_cutoff hδ hs
  exact ⟨b,hb,hsmall,haarGram_continuous hb.continuous,haarGram_smooth_matrix hb,
    haarGram_class hb.classFunction,
    haarGram_nonneg hb.nonneg,haarGram_one hb.continuous hb.one.ne',hnorm,
    fun g hg => (haarGram_small hsmall g hg).trans (by linarith),
    fun _ => haarGram_positive_type hb.continuous,
    fun _ hβ _ => haarGram_wilson hb.continuous hβ,
    haarGram_trace_endpoint hb fun g hg => (hsmall g hg).trans (by linarith)⟩

end
end Paper.ConnectedCutoff
