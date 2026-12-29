import Mathlib.Analysis.Distribution.FourierSchwartz
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Smooth representatives of weak solutions of first order elliptic systems

The coefficients of the first order part are constant and the zero order
coefficient is smooth. The proof tests the weak equation on a cutoff times a
character. Each use of the equation gains one power of decay for the Fourier
transform of a localized solution.
-/
noncomputable section
namespace XuGap.WeakRegularity
open MeasureTheory Filter Topology Set Real
open scoped FourierTransform SchwartzMap ContDiff RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- A smooth function of compact support as a Schwartz function. -/
def compactSchwartz {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] (c : E → W)
    (h : ContDiff ℝ ∞ c) (k : HasCompactSupport c) : 𝓢(E, W) where
  toFun := c
  smooth' := h
  decay' := by
    intro m n
    have a : Continuous (fun x => ‖x‖^m * ‖iteratedFDeriv ℝ n c x‖) :=
      (continuous_norm.pow m).mul (h.continuous_iteratedFDeriv (mod_cast le_top)).norm
    have b : HasCompactSupport (fun x => ‖x‖^m * ‖iteratedFDeriv ℝ n c x‖) :=
      ((k.iteratedFDeriv n).norm).mul_left
    obtain ⟨C,hC⟩ := a.bounded_above_of_compact_support b
    exact ⟨C,fun x => (le_abs_self _).trans (hC x)⟩

/-- Decay of order `k` for the Fourier transform of an integrable function. -/
def Decay (k : ℕ) (w : E → V) : Prop :=
  Integrable w ∧ ∃ C : ℝ, ∀ p, (1+‖p‖)^k * ‖𝓕 w p‖ ≤ C

theorem decay_zero {w : E → V} (h : Integrable w) : Decay 0 w := by
  refine ⟨h,∫ x, ‖w x‖,fun p => ?_⟩
  rw [pow_zero,one_mul]
  exact VectorFourier.norm_fourierIntegral_le_integral_norm _ _ _ _ _

theorem schwartz_weight {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (c : 𝓢(E, W)) (k : ℕ) : Integrable (fun q => (1+‖q‖)^k * ‖c q‖) := by
  have a : Integrable (fun q => 2^(k-1) * (‖q‖^0*‖c q‖ + ‖q‖^k*‖c q‖)) :=
    ((c.integrable_pow_mul volume 0).add (c.integrable_pow_mul volume k)).const_mul _
  refine a.mono' (((continuous_const.add continuous_norm).pow k).mul
    c.continuous.norm).aestronglyMeasurable (Eventually.of_forall fun q => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  have b := add_pow_le zero_le_one (norm_nonneg q) k
  calc
    _ ≤ (2^(k-1)*(1^k+‖q‖^k))*‖c q‖ := mul_le_mul_of_nonneg_right b (norm_nonneg _)
    _ = _ := by rw [one_pow]; ring

section product
variable [CompleteSpace V]

theorem fourier_product (c : 𝓢(E, V →L[ℂ] V)) {w : E → V} (h : Integrable w) (p : E) :
    𝓕 (fun x => c x (w x)) p = ∫ q, (𝓕 (c : E → V →L[ℂ] V) q) (𝓕 w (p-q)) := by
  let d : 𝓢(E, V →L[ℂ] V) := SchwartzMap.fourierTransformCLM ℂ c
  have hd (q : E) : 𝓕 (c : E → V →L[ℂ] V) q = d q := rfl
  have inv (x : E) : c x = ∫ q, 𝐞 (⟪q,x⟫) • d q := by
    have a := c.continuous.fourier_inversion c.integrable d.integrable
    rw [← Real.fourierIntegralInv_eq]
    exact (congrFun a x).symm
  let g (q x : E) : V := 𝐞 (-⟪x,p-q⟫) • d q (w x)
  have gi : Integrable (Function.uncurry g) (volume.prod volume) := by
    have a : Integrable (fun z : E × E => ‖d z.1‖ * ‖w z.2‖) (volume.prod volume) :=
      d.integrable.norm.mul_prod h.norm
    refine a.mono' ?_ (Eventually.of_forall fun z => ?_)
    · have e : Continuous fun z : E × E => 𝐞 (-⟪z.2,p-z.1⟫) :=
        Real.continuous_fourierChar.comp (by fun_prop)
      have f : AEStronglyMeasurable (fun z : E × E => d z.1 (w z.2)) (volume.prod volume) :=
        (ContinuousLinearMap.apply ℂ V).flip.aestronglyMeasurable_comp₂
          (d.continuous.comp continuous_fst).aestronglyMeasurable
          (h.aestronglyMeasurable.comp_quasiMeasurePreserving
            Measure.quasiMeasurePreserving_snd)
      exact e.aestronglyMeasurable.smul f
    · change ‖𝐞 _ • d z.1 (w z.2)‖ ≤ _
      rw [Circle.norm_smul]
      exact (d z.1).le_opNorm _
  have swap := integral_integral_swap gi
  have left (q : E) : ∫ x, g q x = (𝓕 (c : E → V →L[ℂ] V) q) (𝓕 w (p-q)) := by
    rw [hd,Real.fourierIntegral_eq,← ContinuousLinearMap.integral_comp_comm]
    · exact integral_congr_ae (Eventually.of_forall fun x => by
        change _ = d q ((𝐞 (-⟪x,p-q⟫) : ℂ) • w x)
        rw [map_smul]
        rfl)
    exact (Real.fourierIntegral_convergent_iff (p-q)).mpr h
  have right (x : E) : ∫ q, g q x = 𝐞 (-⟪x,p⟫) • c x (w x) := by
    have i : Integrable (fun q => 𝐞 (⟪q,x⟫) • d q) := by
      have a := (Real.fourierIntegral_convergent_iff (μ:=volume) (f:=d) (-x)).mpr d.integrable
      simpa only [inner_neg_right,neg_neg] using a
    rw [inv x]
    have a := (ContinuousLinearMap.apply ℂ V (w x)).integral_comp_comm i
    change ∫ q, (𝐞 (⟪q,x⟫) • d q) (w x) = (∫ q, 𝐞 (⟪q,x⟫) • d q) (w x) at a
    rw [← a,Circle.smul_def,← integral_smul]
    refine integral_congr_ae (Eventually.of_forall fun q => ?_)
    change 𝐞 (-⟪x,p-q⟫) • d q (w x) = (𝐞 (-⟪x,p⟫) : ℂ) • ((𝐞 ⟪q,x⟫ • d q) (w x))
    rw [Circle.smul_def,Circle.smul_def,ContinuousLinearMap.smul_apply,smul_smul,
      ← Circle.coe_mul,← AddChar.map_add_eq_mul]
    congr 3
    rw [inner_sub_right,real_inner_comm q x]
    ring
  rw [Real.fourierIntegral_eq]
  simp_rw [← right,← swap,left]

theorem Decay.mul {k : ℕ} {w : E → V} (h : Decay k w) {c : E → V →L[ℂ] V}
    (s : ContDiff ℝ ∞ c) (t : HasCompactSupport c) : Decay k (fun x => c x (w x)) := by
  let C := compactSchwartz c s t
  let d : 𝓢(E, V →L[ℂ] V) := SchwartzMap.fourierTransformCLM ℂ C
  obtain ⟨hw,K,hK⟩ := h
  have hi : Integrable (fun x => c x (w x)) := by
    obtain ⟨B,hB⟩ := s.continuous.bounded_above_of_compact_support t
    refine (hw.norm.const_mul B).mono'
      ((ContinuousLinearMap.apply ℂ V).flip.aestronglyMeasurable_comp₂
        s.continuous.aestronglyMeasurable hw.aestronglyMeasurable)
      (Eventually.of_forall fun x => ?_)
    exact ((c x).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hB x) (norm_nonneg _))
  refine ⟨hi,(∫ q, (1+‖q‖)^k*‖d q‖)*K,fun p => ?_⟩
  have e : 𝓕 (fun x => c x (w x)) p = ∫ q, d q (𝓕 w (p-q)) := fourier_product C hw p
  rw [e,← integral_mul_const]
  have a : ‖∫ q, ((1+‖p‖)^k : ℝ) • d q (𝓕 w (p-q))‖ ≤ ∫ q, (1+‖q‖)^k*‖d q‖*K := by
    refine norm_integral_le_of_norm_le ((schwartz_weight d k).mul_const K)
      (Eventually.of_forall fun q => ?_)
    rw [norm_smul,Real.norm_of_nonneg (by positivity)]
    have t : 1+‖p‖ ≤ (1+‖q‖)*(1+‖p-q‖) := by
      have r : ‖p‖ ≤ ‖q‖+‖p-q‖ := by
        simpa using norm_add_le q (p-q)
      nlinarith [mul_nonneg (norm_nonneg q) (norm_nonneg (p-q))]
    calc
      _ ≤ ((1+‖q‖)*(1+‖p-q‖))^k * (‖d q‖*‖𝓕 w (p-q)‖) := by
        gcongr
        exact (d q).le_opNorm _
      _ = (1+‖q‖)^k*‖d q‖*((1+‖p-q‖)^k*‖𝓕 w (p-q)‖) := by rw [mul_pow]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hK _) (by positivity)
  rwa [integral_smul,norm_smul,Real.norm_of_nonneg (by positivity)] at a

/-- Enough decay gives a smooth representative. -/
theorem smooth_representative {w : E → V} (h : ∀ k, Decay k w) :
    ∃ g : E → V, ContDiff ℝ ∞ g ∧ w =ᵐ[volume] g := by
  have hw := (h 0).1
  have cont : Continuous (𝓕 w) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (by exact continuous_inner) hw
  have moment (n : ℕ) : Integrable (fun p => ‖p‖^n * ‖𝓕 w p‖) := by
    obtain ⟨C,hC⟩ := (h (n+(Module.finrank ℝ E+1))).2
    have a : Integrable (fun p : E => C * (1+‖p‖)^(-((Module.finrank ℝ E+1:ℕ):ℝ))) :=
      (integrable_one_add_norm (by push_cast; linarith)).const_mul C
    refine a.mono' ((continuous_norm.pow n).mul cont.norm).aestronglyMeasurable
      (Eventually.of_forall fun p => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    have b : 0 < 1+‖p‖ := by positivity
    rw [Real.rpow_neg b.le,Real.rpow_natCast,← div_eq_mul_inv,le_div_iff₀ (by positivity)]
    calc
      _ ≤ ((1+‖p‖)^n * ‖𝓕 w p‖) * (1+‖p‖)^(Module.finrank ℝ E+1) := by
        gcongr
        linarith
      _ = (1+‖p‖)^(n+(Module.finrank ℝ E+1)) * ‖𝓕 w p‖ := by rw [pow_add]; ring
      _ ≤ C := hC p
  have hf : Integrable (𝓕 w) := by
    have a := moment 0
    simp only [pow_zero,one_mul] at a
    exact (integrable_norm_iff cont.aestronglyMeasurable).mp a
  have s : ContDiff ℝ ∞ (𝓕 (𝓕 w)) :=
    Real.contDiff_fourierIntegral (N:=⊤) (fun n _ => moment n)
  refine ⟨𝓕⁻ (𝓕 w),?_,?_⟩
  · rw [Real.fourierIntegralInv_eq_fourierIntegral_comp_neg]
    exact Real.contDiff_fourierIntegral (N:=⊤) (fun n _ => by
      simpa only [norm_neg] using (moment n).comp_neg)
  have ci : Continuous (𝓕⁻ (𝓕 w)) := by
    have e : 𝓕⁻ (𝓕 w) = fun x => 𝓕 (𝓕 w) (-x) :=
      funext fun x => Real.fourierIntegralInv_eq_fourierIntegral_neg _ x
    rw [e]
    exact s.continuous.comp continuous_neg
  apply ae_eq_of_integral_contDiff_smul_eq hw.locallyIntegrable ci.locallyIntegrable
  intro φ hφ kφ
  let c : E → ℂ := fun x => φ x
  have hc : ContDiff ℝ ∞ c := Complex.ofRealCLM.contDiff.comp hφ
  have kc : HasCompactSupport c := kφ.comp_left (g:=fun r : ℝ => (r:ℂ)) Complex.ofReal_zero
  let ψ := compactSchwartz c hc kc
  let θ : 𝓢(E, ℂ) := SchwartzMap.fourierTransformCLM ℂ ψ
  have flip {a : E → ℂ} {b : E → V} (ha : Integrable a) (hb : Integrable b) :
      ∫ q, 𝓕 a q • b q = ∫ x, a x • 𝓕 b x := by
    have r := VectorFourier.integral_fourierIntegral_smul_eq_flip (μ:=(volume : Measure E))
      (ν:=(volume : Measure E)) (L:=innerₗ E) Real.continuous_fourierChar continuous_inner ha hb
    have e : (innerₗ E).flip = innerₗ E := by
      ext x y
      exact real_inner_comm _ _
    rw [e] at r
    exact r
  have inv (x : E) : 𝓕 (fun y => θ (-y)) x = c x := by
    have r := hc.continuous.fourier_inversion ψ.integrable θ.integrable
    have q := congrFun r x
    rwa [Real.fourierIntegralInv_eq_fourierIntegral_comp_neg] at q
  have t : Integrable (fun y => θ (-y)) := θ.integrable.comp_neg
  calc
    ∫ x, φ x • w x = ∫ x, 𝓕 (fun y => θ (-y)) x • w x :=
      integral_congr_ae (Eventually.of_forall fun x => by
        change _ = 𝓕 (fun y => θ (-y)) x • w x
        rw [inv x]
        exact (Complex.coe_smul (φ x) (w x)).symm)
    _ = ∫ x, θ (-x) • 𝓕 w x := flip t hw
    _ = ∫ x, θ x • 𝓕 w (-x) := by
      rw [← integral_neg_eq_self]
      simp only [neg_neg]
    _ = ∫ x, c x • 𝓕 (fun y => 𝓕 w (-y)) x := flip ψ.integrable hf.comp_neg
    _ = _ := integral_congr_ae (Eventually.of_forall fun x => by
        change c x • 𝓕 (fun y => 𝓕 w (-y)) x = φ x • 𝓕⁻ (𝓕 w) x
        rw [Real.fourierIntegralInv_eq_fourierIntegral_comp_neg]
        exact Complex.coe_smul (φ x) _)

end product

#print axioms XuGap.WeakRegularity.fourier_product
#print axioms XuGap.WeakRegularity.Decay.mul
#print axioms XuGap.WeakRegularity.smooth_representative
end XuGap.WeakRegularity
end
