import TargetReconstruction.Statements.EnergyReal

/-! Both partition functions are differentiable in the real coupling by differentiation
under the integral. Positivity of the untwisted partition function gives the quotient rule. -/

namespace TargetReconstruction
open Matrix Complex MeasureTheory Filter Paper
open scoped Topology

namespace Energy

/-- A bounded exponent permits differentiation even for an arbitrary fixed weight.
If the weight is not integrable, every integral is zero by definition. -/
private theorem expIntegral {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {S : Ω → ℝ}
    (hS : Measurable S) {C : ℝ} (hC : ∀ u, |S u| ≤ C) (w : Ω → ℂ) :
    Differentiable ℝ fun β : ℝ => ∫ u, Real.exp (β * S u) • w u ∂μ := by
  have bound (u : Ω) {t A : ℝ} (ht : |t| ≤ A) : ‖Real.exp (t * S u)‖ ≤ Real.exp (A * C) := by
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul ht (hC u) (abs_nonneg _) ((abs_nonneg _).trans ht)
  have tilt (t : ℝ) {v : Ω → ℂ} (hv : Integrable v μ) :
      Integrable (fun u => Real.exp (t * S u) • v u) μ :=
    hv.bdd_smul (Real.exp (|t| * C)) (hS.const_mul t).exp.aestronglyMeasurable
      (Eventually.of_forall fun u => bound u le_rfl)
  by_cases hw : Integrable w μ
  · intro β
    have hn : {t : ℝ | |t| < |β| + 1} ∈ 𝓝 β :=
      continuous_abs.continuousAt.preimage_mem_nhds (gt_mem_nhds (lt_add_one _))
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun t u => Real.exp (t * S u) • w u)
      (F' := fun t u => (Real.exp (t * S u) * S u) • w u)
      hn (Eventually.of_forall fun t => (tilt t hw).aestronglyMeasurable) (tilt β hw)
      (((hS.const_mul β).exp.mul hS).aestronglyMeasurable.smul hw.aestronglyMeasurable)
      ?_ (hw.norm.const_mul (Real.exp ((|β| + 1) * C) * C)) ?_).2.differentiableAt
    · refine Eventually.of_forall fun u t ht => ?_
      rw [norm_smul, norm_mul]
      exact mul_le_mul_of_nonneg_right (mul_le_mul (bound u (le_of_lt ht)) (hC u)
        (norm_nonneg _) (Real.exp_pos _).le) (norm_nonneg _)
    · refine Eventually.of_forall fun u t _ => ?_
      simpa only [one_mul] using (((hasDerivAt_id' t).mul_const (S u)).exp.smul_const (w u))
  · have zero (β : ℝ) : (∫ u, Real.exp (β * S u) • w u ∂μ) = 0 := by
      refine integral_undef fun h => hw ?_
      simpa only [smul_smul, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, one_smul] using tilt (-β) h
    rw [funext zero]
    exact differentiable_const _

/-- The ordinary and twisted plaquettes are both continuous in the links. Their
half-traces sum to a bounded action on the compact configuration space. -/
private theorem plaquetteIntegral {M : ℕ+}
    (g : Lattice M × Fin 4 × Fin 4 → GaugeField M → SU2) (hg : ∀ p, Continuous (g p))
    (c : SU2 → ℝ) (w : GaugeField M → ℂ) :
    Differentiable ℝ fun β : ℝ => ∫ U : GaugeField M,
      (↑(∏ p : Lattice M × Fin 4 × Fin 4, if p.2.1 < p.2.2 then
        Real.exp (β / 2 * (trace (g p U).val).re) * c (g p U) else 1) : ℂ) * w U ∂gaugeMeasure M := by
  let S := fun U => ∑ p : Lattice M × Fin 4 × Fin 4, if p.2.1 < p.2.2 then (trace (g p U).val).re / 2 else 0
  let W := fun U => ∏ p : Lattice M × Fin 4 × Fin 4, if p.2.1 < p.2.2 then c (g p U) else 1
  have hS : Continuous S := by
    refine continuous_finsetSum _ fun p _ => ?_
    split_ifs
    · exact (continuous_re.comp (Continuous.matrix_trace (continuous_subtype_val.comp (hg p)))).div_const _
    · exact continuous_const
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hS.continuousOn
  have factor (β : ℝ) (U : GaugeField M) :
      (∏ p : Lattice M × Fin 4 × Fin 4, if p.2.1 < p.2.2 then
        Real.exp (β / 2 * (trace (g p U).val).re) * c (g p U) else 1) = Real.exp (β * S U) * W U := by
    unfold S W
    rw [Finset.mul_sum, Real.exp_sum, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p _ => ?_
    split_ifs
    · rw [div_mul_eq_mul_div, mul_div_assoc]
    · simp
  simp_rw [factor, Complex.ofReal_mul, mul_assoc]
  simpa only [Complex.real_smul] using expIntegral (gaugeMeasure M) hS.measurable
    (C := C) (fun U => hC U (Set.mem_univ U)) (fun U => (W U : ℂ) * w U)

theorem quotientSmooth : QuotientSmooth := by
  intro N c hc
  have hP : Differentiable ℝ fun β => twistedIntegral N β c :=
    plaquetteIntegral (M := N * 2)
      (fun p U => fluxSign p.1 p.2.1 p.2.2 * plaquette U p.1 p.2.1 p.2.2)
      (fun p => continuous_const.mul (plaquette_continuous p.1 p.2.1 p.2.2)) c
      (fun U => berezin (gaussian (onSpin chargeConj * periodicOverlap (fermionLinks U))))
  have hA : Differentiable ℝ fun β => latticeIntegral (N := N) β c (fun _ => 1) :=
    plaquetteIntegral (M := N * 2) (fun p U => plaquette U p.1 p.2.1 p.2.2)
      (fun p => plaquette_continuous p.1 p.2.1 p.2.2) c
      (fun U => berezin (gaussian (onSpin chargeConj * overlap (opposite N) (fermionLinks U)) * 1))
  have hp : Differentiable ℝ (partitionP N c) := reCLM.differentiable.comp (hP.div_const (massIntegral N))
  have ha : Differentiable ℝ (partitionA N c) := reCLM.differentiable.comp (hA.div_const (massIntegral N))
  exact hp.div ha fun β => (partitionA_pos N hc β).ne'

end Energy
end TargetReconstruction
