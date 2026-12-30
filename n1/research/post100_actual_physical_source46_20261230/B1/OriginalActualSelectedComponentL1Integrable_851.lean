import XuGap.OriginalMarkedJoinedGaussianIntegral944
import XuGap.OriginalSelectedGaussianComponent944
import XuGap.OriginalMarkedComplexCover944

/-! The complete signed coefficient is integrated in the same selected
coordinates as the real majorant in (12.9). The coefficient contains
all compulsory fields, tags, scores, and marked occurrences; its
pointwise majorant is an explicit remaining physical source input. -/
namespace XuGap
open Matrix MeasureTheory Set
open scoped Matrix BigOperators ENNReal
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem originalSelectedSignedL1_851
    (Q : Matrix ι ι ℝ) (hQ : Q.PosDef) (β : ℂ) (hβ : 0 < β.re)
    (f : (ι → ℝ) → ℂ) (hf : Measurable f) :
    (∫⁻ z, ENNReal.ofReal ‖MagneticGrid.originalJoinedDensity944 Q β z * f z‖) =
      ENNReal.ofReal ((‖β‖ / β.re)^((Fintype.card ι:ℝ)/2)) *
      (∫⁻ z, ENNReal.ofReal ‖f z‖ ∂originalGaussianMeasure944 (β.re • Q)) := by
  let Qr := β.re • Q
  let Z := originalGaussianPartition944 Qr
  let c := (‖β‖ / β.re)^((Fintype.card ι:ℝ)/2)
  have hZ : 0 < Z := originalGaussianPartitionPositive944 Qr (originalPositiveCovarianceScale944 hQ hβ)
  have hc : 0 ≤ c := Real.rpow_nonneg (div_nonneg (norm_nonneg _) hβ.le) _
  have hd : Measurable (originalGaussianDensity944 Qr) := by
    unfold originalGaussianDensity944
    have h := originalRealQuadraticMeas944 Qr
    fun_prop
  have hm : Measurable (fun z => ENNReal.ofReal ‖f z‖) := by fun_prop
  have he (z : ι → ℝ) : ENNReal.ofReal ‖MagneticGrid.originalJoinedDensity944 Q β z * f z‖ =
      ENNReal.ofReal c * ((ENNReal.ofReal Z)⁻¹ * (originalGaussianDensity944 Qr z * ENNReal.ofReal ‖f z‖)) := by
    rw [norm_mul, MagneticGrid.originalJoinedDensity944, originalComplexDensityMagnitude944 Q hQ β hβ]
    change ENNReal.ofReal ((c * (Real.exp (-originalRealQuadratic944 Qr z/2)/Z)) * ‖f z‖) = _
    rw [ENNReal.ofReal_mul (mul_nonneg hc (div_nonneg (Real.exp_pos _).le hZ.le)),
      ENNReal.ofReal_mul hc, ENNReal.ofReal_div_of_pos hZ]
    unfold originalGaussianDensity944
    rw [div_eq_mul_inv]
    ac_rfl
  change (∫⁻ z, ENNReal.ofReal ‖MagneticGrid.originalJoinedDensity944 Q β z * f z‖) =
    ENNReal.ofReal c * (∫⁻ z, ENNReal.ofReal ‖f z‖ ∂originalGaussianMeasure944 Qr)
  simp_rw [he]
  rw [originalGaussianMeasure944, lintegral_smul_measure, lintegral_withDensity_eq_lintegral_mul _ hd hm]
  have hZn : ENNReal.ofReal Z ≠ 0 := ne_of_gt (ENNReal.ofReal_pos.mpr hZ)
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr hZn)]
  rfl


variable {γ κ χ : Type} [Fintype γ] [Fintype κ] [Fintype χ]

/-- Signed absolute coefficient bound (12.9) on the one complete selected
marginal, including the genuine complex-density cover charge. -/
theorem originalSelectedSignedComponentBound851
    (Q C : Matrix ι ι ℝ) (hQ : Q.PosDef) (β : ℂ) (hβ : 0 < β.re)
    {K D a R B S : ℝ} (hK : 0 < K) (hC : (β.re • Q)*C=1)
    (hcap : (K • (1:Matrix ι ι ℝ)-C).PosSemidef)
    (ha : 0≤a) (has : 2*a≤1/(2*K)) (e : κ×χ↪ι)
    (d : γ→ι→ℝ) (x : γ→ℝ) (F : γ→(ι→ℝ)→ℝ)
    (hd : ∀ g i,0≤d g i) (hx : ∀ g,0≤x g)
    (hD : ∀ g,∑ i,d g i≤D)
    (hsmall : ∀ i,16*(∑ g,d g i*x g)≤1/(2*K))
    (hF : ∀ g z,0≤F g z) (hmF : ∀ g,Measurable (F g))
    (hFbound : ∀ g z,F g z≤x g*Real.exp (2*x g*(1+∑ i,d g i*(z i)^2)))
    (k : ℕ) (score bounded : (ι→ℝ)→ℝ) (hS : 0≤S) (hmS : Measurable score)
    (hscore : ∀ z,0≤score z ∧ score z≤S*(1+∑ i,(z i)^2)^k)
    (hB : 0≤B) (hbounded : ∀ z,0≤bounded z ∧ bounded z≤B)
    (f : (ι→ℝ)→ℂ) (hf : Measurable f)
    (henv : ∀ z, ENNReal.ofReal ‖f z‖ ≤
      ENNReal.ofReal (bounded z*(∏ g,F g z)*score z)*
      ({z:ι→ℝ|∀ j:κ,R^2≤∑ c:χ,(z (e (j,c)))^2}.indicator (fun _=>1) z)) :
    (∫⁻ z, ENNReal.ofReal ‖MagneticGrid.originalJoinedDensity944 Q β z * f z‖) ≤
      ENNReal.ofReal ((‖β‖/β.re)^((Fintype.card ι:ℝ)/2)) *
      (ENNReal.ofReal B*
        (ENNReal.ofReal ((∏ g,x g)^4*Real.exp ((8+16*K*D)*(∑ g,x g))))^(1/4:ℝ)*
        (ENNReal.ofReal (Real.exp ((2*a*K*(Fintype.card χ:ℝ)-a*R^2)*(Fintype.card κ:ℝ))))^(1/4:ℝ)*
        (ENNReal.ofReal (S^2*((2*k).factorial:ℝ)*
          (4*(1+K)*((Fintype.card ι:ℝ)+1))^(2*k)*Real.exp (3/4)))^(1/2:ℝ)) := by
  rw [originalSelectedSignedL1_851 Q hQ β hβ f hf]
  apply mul_le_mul_left'
  apply (lintegral_mono henv).trans
  exact originalSelectedGaussianComponent944 C (β.re • Q) hK
    (originalPositiveCovarianceScale944 hQ hβ) hC hcap ha has e d x F hd hx hD hsmall hF hmF
    hFbound k score bounded hS hmS hscore hB hbounded


/-- The actual `Integrable` requirement of joined complex factorization
follows from a finite bound on the one selected real marginal; no
independent complex absolute-integrability hypothesis remains. -/
theorem originalSelectedSignedIntegrable851
    (Q : Matrix ι ι ℝ) (hQ : Q.PosDef) (β : ℂ) (hβ : 0 < β.re)
    (f : (ι → ℝ) → ℂ) (hf : Measurable f)
    (H : ℝ≥0∞) (hH : H ≠ ⊤)
    (hbound : (∫⁻ z, ENNReal.ofReal ‖f z‖ ∂originalGaussianMeasure944 (β.re • Q)) ≤ H) :
    Integrable (fun z => MagneticGrid.originalJoinedDensity944 Q β z * f z) := by
  constructor
  · apply Measurable.aestronglyMeasurable
    unfold MagneticGrid.originalJoinedDensity944
    have h := originalRealQuadraticMeas944 Q
    fun_prop
  · rw [hasFiniteIntegral_iff_norm, originalSelectedSignedL1_851 Q hQ β hβ f hf]
    exact lt_of_le_of_lt (mul_le_mul_left' hbound _) (lt_top_iff_ne_top.mpr (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hH))

#print axioms originalSelectedSignedIntegrable851
#print axioms originalSelectedSignedComponentBound851
#print axioms originalSelectedSignedL1_851
end
end XuGap
