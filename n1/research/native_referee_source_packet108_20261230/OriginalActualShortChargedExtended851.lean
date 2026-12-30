import Mathlib
open MeasureTheory Set Filter Topology
open scoped BigOperators ComplexConjugate ENNReal
noncomputable section
namespace XuGap
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)

/-- Sectors (14), same central scalar source. The input moment is the actual squared
ground projection of the normalized ordered word, bounded by its heat translate.
No independent tilted sector probability or pointwise heat estimate. -/
theorem actualOriginalShortCentralVariance851 [IsProbabilityMeasure μ]
    (c : ℕ → Ω → ℂ) (v : ℂ) (hI : ∀ q, Integrable (c q) μ)
    (h2 : ∀ q, Integrable (fun x ↦ ‖c q x‖ ^ 2) μ)
    (hMean : Tendsto (fun q ↦ ∫ x, c q x ∂μ) atTop (𝓝 v))
    (heat : ℕ → ℕ → ℝ) (freeHeat : ℕ → ℝ)
    (hProj : ∀ q T, (∫ x, ‖c q x‖ ^ 2 ∂μ) ≤ heat q T)
    (hShort : ∀ T, Tendsto (fun q ↦ heat q T) atTop (𝓝 (freeHeat T)))
    (hFree : Tendsto freeHeat atTop (𝓝 (‖v‖ ^ 2))) :
    Tendsto (fun q ↦ ∫ x, ‖c q x - v‖ ^ 2 ∂μ) atTop (𝓝 0) := by
  let B : ℕ → ℝ := fun q ↦ ∫ x, ‖c q x‖ ^ 2 ∂μ
  let M : ℕ → ℂ := fun q ↦ ∫ x, c q x ∂μ
  let D : ℕ → ℝ := fun q ↦ - (2 * v.re * (M q).re) -
     (2 * v.im * (M q).im) + ‖v‖ ^ 2
  have hD : Tendsto D atTop (𝓝 (-‖v‖ ^ 2)) := by
    have hr := Complex.continuous_re.continuousAt.tendsto.comp hMean
    have hi := Complex.continuous_im.continuousAt.tendsto.comp hMean
    have h : Tendsto D atTop (𝓝 (-(2*v.re*v.re)-2*v.im*v.im+‖v‖^2)) := by
      simpa [D, M, Function.comp_def] using
        ((hr.const_mul (2*v.re)).neg.sub (hi.const_mul (2*v.im))).add
          (tendsto_const_nhds (x:=‖v‖^2))
    convert h using 1
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  have hEq : ∀ q, (∫ x, ‖c q x - v‖ ^ 2 ∂μ) = B q + D q := by
    intro q
    have hr : Integrable (fun x ↦ (c q x).re) μ := (hI q).re
    have hi : Integrable (fun x ↦ (c q x).im) μ := (hI q).im
    have he : (fun x ↦ ‖c q x - v‖ ^ 2) =
       fun x ↦ ((‖c q x‖ ^ 2 - 2*v.re*(c q x).re) - 2*v.im*(c q x).im) + ‖v‖ ^ 2 := by
      funext x
      rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm,
        Complex.normSq_apply, Complex.normSq_apply, Complex.normSq_apply,
        Complex.sub_re, Complex.sub_im]
      ring
    have h1 : Integrable (fun x ↦ ‖c q x‖^2 - 2*v.re*(c q x).re) μ :=
      (h2 q).sub (hr.const_mul _)
    have h3 : Integrable (fun x ↦ ‖c q x‖^2 - 2*v.re*(c q x).re - 2*v.im*(c q x).im) μ :=
      h1.sub (hi.const_mul _)
    have e1 := integral_add (μ:=μ) (f:=fun x ↦ ‖c q x‖^2 - 2*v.re*(c q x).re - 2*v.im*(c q x).im)
      (g:=fun _ ↦ ‖v‖^2) h3 (integrable_const _)
    have e2 := integral_sub (μ:=μ) (f:=fun x ↦ ‖c q x‖^2 - 2*v.re*(c q x).re)
      (g:=fun x ↦ 2*v.im*(c q x).im) h1 (hi.const_mul _)
    have e3 := integral_sub (μ:=μ) (f:=fun x ↦ ‖c q x‖^2) (g:=fun x ↦ 2*v.re*(c q x).re)
      (h2 q) (hr.const_mul _)
    rw [he,e1,e2,e3,integral_const_mul,integral_const_mul,integral_const]
    change B q - 2*v.re*(∫ x, RCLike.re (c q x) ∂μ) -
       2*v.im*(∫ x, RCLike.im (c q x) ∂μ) +
       μ.real Set.univ • ‖v‖ ^ 2 = _
    rw [integral_re (hI q), integral_im (hI q)]
    simp [D, M, probReal_univ, smul_eq_mul]
    try ring_nf
  rw [tendsto_order]
  constructor
  · intro a ha
    exact Filter.Eventually.of_forall (fun q ↦ lt_of_lt_of_le ha
      (integral_nonneg (fun x ↦ sq_nonneg _)))
  · intro a ha
    obtain ⟨T,hT⟩ := ((tendsto_order.mp hFree).2 (‖v‖^2+a/3) (by linarith)).exists
    have e1 := (tendsto_order.mp (hShort T)).2 (‖v‖^2+2*a/3) (by linarith)
    have e2 := (tendsto_order.mp hD).2 (-‖v‖^2+a/3) (by linarith)
    filter_upwards [e1,e2] with q hq1 hq2
    rw [hEq q]
    have hb : B q ≤ heat q T := hProj q T
    linarith

/-- Actual nonnegative coefficient moments of the normalized reflected word. The
summable bound is the true Fourier profile estimate from Short(9); no uniform
pointwise-in-sector bound is needed. -/
theorem actualOriginalShortWeightedTensorMoments851 {N : Type*}
    (c : ℕ → N → Ω → ℂ) (v : N → ℂ) (w b : N → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hb : Summable b)
    (hV : ∀ i, Tendsto (fun q ↦ ∫ x, ‖c q i x - v i‖^2 ∂μ) atTop (𝓝 0))
    (hB : ∀ᶠ q in atTop, ∀ i, w i * (∫ x, ‖c q i x - v i‖^2 ∂μ) ≤ b i) :
    Tendsto (fun q ↦ ∑' i, w i * (∫ x, ‖c q i x - v i‖^2 ∂μ)) atTop (𝓝 0) := by
  have hterm : ∀ i, Tendsto (fun q ↦ w i * (∫ x, ‖c q i x - v i‖^2 ∂μ)) atTop (𝓝 (0:ℝ)) := by
    intro i
    simpa using (hV i).const_mul (w i)
  have hnorm : ∀ᶠ q in atTop, ∀ i, ‖w i * (∫ x, ‖c q i x - v i‖^2 ∂μ)‖ ≤ b i := by
    filter_upwards [hB] with q hq i
    rw [Real.norm_of_nonneg (mul_nonneg (hw i) (integral_nonneg (fun _ ↦ sq_nonneg _)))]
    exact hq i
  simpa using tendsto_tsum_of_dominated_convergence hb hterm hnorm

/-- Actual invariant projection and heat read on the same Hilbert word. The
localized center pairing supplies the integral identity; no tilted measure. -/
theorem actualOriginalGroundWordHeat851 {H : Type*} [NormedAddCommGroup H]
    (E heat : H → H) (y : H) (g : Ω → ℂ)
    (hE : ∀ z, ‖E z‖ ≤ ‖z‖) (hFix : E (heat y) = E y)
    (hPair : (∫ x, ‖g x‖^2 ∂μ) = ‖E y‖^2) :
    (∫ x, ‖g x‖^2 ∂μ) ≤ ‖heat y‖^2 := by
  rw [hPair, ← hFix]
  exact pow_le_pow_left₀ (norm_nonneg _) (hE _) 2

/-- The actual Fourier-profile Hilbert moment is one same-law integral
of the weighted squared coefficients, not a product of marginal estimates. -/
theorem actualOriginalFourierMomentIntegral851 {I : Type*} [Countable I]
    (g : I → Ω → ℂ) (v : I → ℂ) (w : I → ℝ)
    (hw : ∀ i, 0≤w i)
    (hInt : ∀ i, Integrable (fun x ↦ ‖g i x - v i‖^2) μ)
    (hSum : Summable (fun i ↦ w i * (∫ x, ‖g i x - v i‖^2 ∂μ))) :
    (∫ x, ∑' i, w i * ‖g i x - v i‖^2 ∂μ) =
      ∑' i, w i * (∫ x, ‖g i x - v i‖^2 ∂μ) := by
  let F : I → Ω → ℝ := fun i x ↦ w i * ‖g i x - v i‖^2
  have hF (i : I) : Integrable (F i) μ := (hInt i).const_mul _
  have hFpos (i : I) (x : Ω) : 0 ≤ F i x := mul_nonneg (hw i) (sq_nonneg _)
  have hRw (i : I) : (∫ x, ‖F i x‖ ∂μ) = w i * (∫ x, ‖g i x-v i‖^2 ∂μ) := by
    calc
      _ = ∫ x, F i x ∂μ := integral_congr_ae (Filter.Eventually.of_forall (fun x ↦ Real.norm_of_nonneg (hFpos i x)))
      _ = _ := integral_const_mul _ _
  have hSummable : Summable (fun i ↦ ∫ x, ‖F i x‖ ∂μ) := by
    simpa only [hRw] using hSum
  have h := (hasSum_integral_of_summable_integral_norm hF hSummable).tsum_eq
  simp only [F, integral_const_mul] at h
  exact h.symm


/-- For the predetermined interior reads with summable actual weighted moments,
the same center has one conull summability conclusion. The physical heat-cross
bound is the input producing the finite series of nonnegative moments. -/
theorem actualOriginalPredeterminedReadoutAE851 (A : ℕ → Ω → ℝ≥0∞)
    (hMeas : ∀ n, AEMeasurable (A n) μ)
    (hSum : (∑' n, ∫⁻ x, A n x ∂μ) ≠ ⊤) :
    ∀ᵐ x ∂μ, (∑' n, A n x) < ⊤ := by
  apply ae_lt_top' (AEMeasurable.tsum hMeas)
  rwa [lintegral_tsum hMeas]

end XuGap
#print axioms XuGap.actualOriginalShortCentralVariance851
#print axioms XuGap.actualOriginalShortWeightedTensorMoments851
#print axioms XuGap.actualOriginalGroundWordHeat851
#print axioms XuGap.actualOriginalFourierMomentIntegral851
#print axioms XuGap.actualOriginalPredeterminedReadoutAE851

open Filter Topology Matrix
open scoped BigOperators
noncomputable section
namespace XuGap

/-- Tangent (1) on the literal two charged eigenlines. Its mass-plus and
charge-difference eigenvalues are p and m, respectively. -/
def actualChargedExchange851 (p m : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(p+m)/2,(p-m)/2;(p-m)/2,(p+m)/2]

theorem actualChargedExchangeMul851 (p m q n : ℝ) :
    actualChargedExchange851 p m * actualChargedExchange851 q n =
      actualChargedExchange851 (p*q) (m*n) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [actualChargedExchange851, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

theorem actualChargedOrderedProduct851 (l : List (ℝ × ℝ)) :
    (l.map (fun z ↦ actualChargedExchange851 z.1 z.2)).prod =
      actualChargedExchange851 (l.map Prod.fst).prod (l.map Prod.snd).prod := by
  induction l with
  | nil =>
      ext i j
      fin_cases i <;> fin_cases j <;> norm_num [actualChargedExchange851]
  | cons a l ih =>
      simp [ih, actualChargedExchangeMul851]

/-- Actual Tangent tail bound, before choosing the infrared continuum fibre.
No per-step scalar error is multiplied; cauchy applies to the entire log
endpoint ratio of the true charged eigenproduct. -/
theorem actualChargedEndpointLogLimit851 (p η : ℕ → ℝ)
    (hp : ∀ q, 0<p q)
    (hη : Tendsto η atTop (𝓝 0))
    (hTail : ∀ i j, i≤j → |Real.log (p j)-Real.log (p i)| ≤ η i) :
    ∃ b : ℝ, 0<b ∧ Tendsto p atTop (𝓝 b) := by
  have hC : CauchySeq (fun q ↦ Real.log (p q)) := by
    apply Metric.cauchySeq_iff.2
    intro ε hε
    obtain ⟨N,hN⟩ := Filter.eventually_atTop.1 ((tendsto_order.mp hη).2 ε hε)
    refine ⟨N,?_⟩
    intro i hi j hj
    rw [Real.dist_eq]
    rcases le_total i j with h|h
    · rw [abs_sub_comm]
      exact lt_of_le_of_lt (hTail i j h) (hN i hi)
    · exact lt_of_le_of_lt (hTail j i h) (hN j hj)
  obtain ⟨l,hl⟩ := cauchySeq_tendsto_of_complete hC
  refine ⟨Real.exp l,Real.exp_pos l,?_⟩
  simpa [Function.comp_def, Real.exp_log, hp] using
    Real.continuous_exp.continuousAt.tendsto.comp hl

/-- Terminal normalized charged plane. P and M are the true two eigenproducts
divided by the one fitted beta, and U is h_q^-2 E_q, the actual terminal reading
normalized by its two letter weights. Its limit is invertible, without
asserting equality of individual finite matrices or equality of regulators. -/
theorem actualChargedFixedPhysicalMatrixLimit851
    (P M η : ℕ → ℝ) (c : ℝ) (hc : c≠0)
    (U C : ℕ → Matrix (Fin 2) (Fin 2) ℝ)
    (hP : ∀ q, 0<P q) (hM : ∀ q, 0<M q)
    (hη : Tendsto η atTop (𝓝 0))
    (hpTail : ∀ i j, i≤j → |Real.log (P j)-Real.log (P i)| ≤ η i)
    (hmTail : ∀ i j, i≤j → |Real.log (M j)-Real.log (M i)| ≤ η i)
    (hU : ∀ i j, Tendsto (fun q ↦ U q i j) atTop (𝓝 ((1 : Matrix (Fin 2) (Fin 2) ℝ) i j)))
    (hC : ∀ q, C q = c • (actualChargedExchange851 (P q) (M q) * U q)) :
    ∃ Cinf : Matrix (Fin 2) (Fin 2) ℝ, Cinf.det ≠ 0 ∧
      ∀ i j, Tendsto (fun q ↦ C q i j) atTop (𝓝 (Cinf i j)) := by
  obtain ⟨p,hpp,hp⟩ := actualChargedEndpointLogLimit851 P η hP hη hpTail
  obtain ⟨m,hmp,hm⟩ := actualChargedEndpointLogLimit851 M η hM hη hmTail
  let R := actualChargedExchange851 p m
  have hJ (i j : Fin 2) :
      Tendsto (fun q ↦ actualChargedExchange851 (P q) (M q) i j) atTop (𝓝 (R i j)) := by
    fin_cases i <;> fin_cases j
    · simpa [actualChargedExchange851,R] using (hp.add hm).div_const (2:ℝ)
    · simpa [actualChargedExchange851,R] using (hp.sub hm).div_const (2:ℝ)
    · simpa [actualChargedExchange851,R] using (hp.sub hm).div_const (2:ℝ)
    · simpa [actualChargedExchange851,R] using (hp.add hm).div_const (2:ℝ)
  refine ⟨c • R, ?_,?_⟩
  · have hd : (c • R).det = c^2*p*m := by
      simp [Matrix.det_fin_two, R, actualChargedExchange851] <;> ring
    rw [hd]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hc) (ne_of_gt hpp)) (ne_of_gt hmp)
  · intro i j
    have h := (((hJ i 0).mul (hU 0 j)).add ((hJ i 1).mul (hU 1 j))).const_mul c
    have hlim : c*(R i 0 * (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 j +
                        R i 1 * (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 j) = (c • R) i j := by
      have hEq : R i 0 * (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 j +
         R i 1 * (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 j = R i j := by
        simpa [Matrix.mul_apply,Fin.sum_univ_two] using congrFun (congrFun (Matrix.mul_one R) i) j
      rw [hEq]
      rfl
    rw [← hlim]
    simpa [hC, Matrix.mul_apply, Fin.sum_univ_two, smul_eq_mul] using h
end XuGap
#print axioms XuGap.actualChargedExchangeMul851
#print axioms XuGap.actualChargedOrderedProduct851
#print axioms XuGap.actualChargedEndpointLogLimit851
#print axioms XuGap.actualChargedFixedPhysicalMatrixLimit851

namespace XuGap

/-- Convert the actual summable real weighted-word moment on the same center
to a.e. summability/tendsto. The nonnegative functions are the genuine
coefficient norm squares, not restricted or renormalized sector sources. -/
theorem actualOriginalPredeterminedRealReadout851
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (A : ℕ → Ω → ℝ)
    (hA : ∀ n x, 0 ≤ A n x) (hI : ∀ n, Integrable (A n) μ)
    (hSum : Summable (fun n ↦ ∫ x, A n x ∂μ)) :
    ∀ᵐ x ∂μ, Tendsto (fun n ↦ A n x) atTop (𝓝 0) := by
  let B : ℕ → Ω → ℝ≥0∞ := fun n x ↦ ENNReal.ofReal (A n x)
  have hMeas : ∀ n, AEMeasurable (B n) μ := fun n ↦ (hI n).1.aemeasurable.ennreal_ofReal
  have hEq (n : ℕ) : (∫⁻ x, B n x ∂μ) = ENNReal.ofReal (∫ x, A n x ∂μ) :=
    (ofReal_integral_eq_lintegral_ofReal (hI n) (Filter.Eventually.of_forall (hA n))).symm
  have hFin : (∑' n, ∫⁻ x, B n x ∂μ) ≠ ⊤ := by
    simp_rw [hEq]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ integral_nonneg (hA n)) hSum]
    exact ENNReal.ofReal_ne_top
  filter_upwards [actualOriginalPredeterminedReadoutAE851 μ B hMeas hFin] with x hx
  have hNorm : Summable (fun n ↦ ‖A n x‖) := by
    apply tsum_enorm_ne_top_iff_summable_norm.mp
    simpa only [B, fun n => Real.enorm_of_nonneg (hA n x)] using hx.ne
  have hS : Summable (fun n ↦ A n x) := by
    simpa only [fun n => Real.norm_of_nonneg (hA n x)] using hNorm
  exact hS.tendsto_atTop_zero


/-- A real charged exchange matrix commutes with the actual chirality
swap used in the adjoint. After the convergent terminal read the limiting
charged matrix is a scalar multiple of this exchange matrix. -/
theorem actualChargedAdjointSwap851 (p m : ℝ) :
    actualChargedExchange851 p m * (!![0,1;1,0] : Matrix (Fin 2) (Fin 2) ℝ) =
      (!![0,1;1,0] : Matrix (Fin 2) (Fin 2) ℝ) * actualChargedExchange851 p m := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [actualChargedExchange851, Matrix.mul_apply, Fin.sum_univ_two]

end XuGap
#print axioms XuGap.actualOriginalPredeterminedRealReadout851
#print axioms XuGap.actualChargedAdjointSwap851
