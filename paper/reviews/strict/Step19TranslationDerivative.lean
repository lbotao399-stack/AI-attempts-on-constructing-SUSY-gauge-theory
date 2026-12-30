import Paper.TargetTests

namespace Paper
open Matrix Complex Filter
open scoped Topology
noncomputable section
set_option simprocs false

private lemma hat00_actual (x : Fin 4 → ℝ) :
    hat x 0 0 = ((x 3-x 2:ℝ):ℂ) := by
  unfold hat
  rw [Fin.sum_univ_four]
  change ((-1*x 0:ℝ):ℂ)*0 + ((-1*x 1:ℝ):ℂ)*0 +
    ((-1*x 2:ℝ):ℂ)*1 + ((1*x 3:ℝ):ℂ)*1 = _
  push_cast
  ring
private lemma hat11_actual (x : Fin 4 → ℝ) :
    hat x 1 1 = ((x 3+x 2:ℝ):ℂ) := by
  unfold hat
  rw [Fin.sum_univ_four]
  change ((-1*x 0:ℝ):ℂ)*0 + ((-1*x 1:ℝ):ℂ)*0 +
    ((-1*x 2:ℝ):ℂ)*(-1) + ((1*x 3:ℝ):ℂ)*1 = _
  push_cast
  ring
private lemma hat01_actual (x : Fin 4 → ℝ) :
    hat x 0 1 = -(x 0:ℂ) + I*(x 1:ℂ) := by
  unfold hat
  rw [Fin.sum_univ_four]
  change ((-1*x 0:ℝ):ℂ)*1 + ((-1*x 1:ℝ):ℂ)*(-I) +
    ((-1*x 2:ℝ):ℂ)*0 + ((1*x 3:ℝ):ℂ)*0 = _
  push_cast
  ring
private lemma hat_injective_actual : Function.Injective hat := by
  intro x y h
  have d0 := congrArg Complex.re (congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 0) h)
  have d1 := congrArg Complex.re (congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 1 1) h)
  have d2 := congrArg Complex.re (congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 1) h)
  have d3 := congrArg Complex.im (congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 1) h)
  change (hat x 0 0).re = (hat y 0 0).re at d0
  change (hat x 1 1).re = (hat y 1 1).re at d1
  change (hat x 0 1).re = (hat y 0 1).re at d2
  change (hat x 0 1).im = (hat y 0 1).im at d3
  rw [hat00_actual,hat00_actual,Complex.ofReal_re,Complex.ofReal_re] at d0
  rw [hat11_actual,hat11_actual,Complex.ofReal_re,Complex.ofReal_re] at d1
  rw [hat01_actual,hat01_actual] at d2 d3
  norm_num [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,Complex.neg_re,Complex.neg_im] at d2 d3
  funext i
  fin_cases i
  · exact d2
  · exact d3
  · change x 2 = y 2; linarith
  · change x 3 = y 3; linarith
private theorem lorentz_one_exact : lorentz (1 : SpecialLinearGroup (Fin 2) ℂ) = 1 := by
  apply Matrix.mulVec_injective
  funext x
  rw [Matrix.one_mulVec]
  apply hat_injective_actual
  have hh := test_lorentz (1 : SpecialLinearGroup (Fin 2) ℂ) x
  change hat (lorentz 1 *ᵥ x) = (1 : Matrix (Fin 2) (Fin 2) ℂ) * hat x * (1 : Matrix (Fin 2) (Fin 2) ℂ)ᴴ at hh
  simpa only [Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one] using hh

private theorem translation_add_apply {T : QuantumTheory} (h : IsWightman T) (b c : Space)
    (ψ : T.H) : T.poincare (b+c) 1 ψ = T.poincare b 1 (T.poincare c 1 ψ) := by
  have eq := congrArg (fun E : T.H ≃ₗᵢ[ℂ] T.H => E ψ) (h.poincare_mul b c 1 1)
  simpa only [lorentz_one_exact, Matrix.one_mulVec, WithLp.toLp_ofLp, one_mul,
    LinearIsometryEquiv.trans_apply] using eq

private lemma tendsto_varying_isometry {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    {l : Filter ℝ} {f : ℝ → H} {z : H} (hf : Tendsto f l (𝓝 z))
    (U : ℝ → H ≃ₗᵢ[ℂ] H) (hu : Tendsto (fun t => U t z) l (𝓝 z)) :
    Tendsto (fun t => U t (f t)) l (𝓝 z) := by
  rw [Metric.tendsto_nhds] at hf hu ⊢
  intro ε hε
  filter_upwards [hf (ε/2) (by linarith),hu (ε/2) (by linarith)] with t ht hs
  calc
    dist (U t (f t)) z ≤ dist (U t (f t)) (U t z) + dist (U t z) z :=
      dist_triangle _ _ _
    _ = dist (f t) z + dist (U t z) z := by rw [(U t).dist_map]
    _ < ε := by linarith

/-- Actual target translation differentiability is additive in direction.
Only the stated strong continuity and group law are used; no uniform
operator differentiability is assumed. -/
theorem translation_hasDerivAt_add {T : QuantumTheory} (h : IsWightman T)
    (b c : Space) (ψ d_b d_c : T.H)
    (hb : HasDerivAt (fun t : ℝ => T.poincare (t • b) 1 ψ) d_b 0)
    (hc : HasDerivAt (fun t : ℝ => T.poincare (t • c) 1 ψ) d_c 0) :
    HasDerivAt (fun t : ℝ => T.poincare (t • (b+c)) 1 ψ) (d_b+d_c) 0 := by
  have hz : T.poincare 0 1 ψ = ψ := by rw [h.poincare_one]; rfl
  rw [hasDerivAt_iff_tendsto_slope_zero] at hb hc ⊢
  simp only [zero_add,zero_smul,hz] at hb hc ⊢
  have hcont : Continuous (fun t : ℝ => T.poincare (t • b) 1 d_c) :=
    (h.poincare_continuous d_c).comp (Continuous.prodMk
      (continuous_id.smul continuous_const) continuous_const)
  have hu : Tendsto (fun t : ℝ => T.poincare (t • b) 1 d_c)
      (𝓝[≠] 0) (𝓝 d_c) := by
    have g := hcont.continuousAt (x:=0)
    change Tendsto (fun t : ℝ => T.poincare (t • b) 1 d_c) (𝓝 0) (𝓝 (T.poincare (0 • b) 1 d_c)) at g
    rw [zero_smul,h.poincare_one] at g
    exact g.mono_left nhdsWithin_le_nhds
  have hm := tendsto_varying_isometry hc (fun t => T.poincare (t • b) 1) hu
  have hsum := hb.add hm
  have heq : (fun t : ℝ => t⁻¹ • (T.poincare (t • (b+c)) 1 ψ - ψ)) =
    (fun t : ℝ => t⁻¹ • (T.poincare (t • b) 1 ψ - ψ) +
      T.poincare (t • b) 1 (t⁻¹ • (T.poincare (t • c) 1 ψ - ψ))) := by
    funext t
    rw [smul_add, translation_add_apply h]
    have eq : T.poincare (t • b) 1 (T.poincare (t • c) 1 ψ) - ψ =
      (T.poincare (t • b) 1 ψ - ψ) +
        T.poincare (t • b) 1 (T.poincare (t • c) 1 ψ - ψ) := by
      rw [map_sub]
      abel
    rw [eq,smul_add]
    let L : T.H →L[ℝ] T.H := (T.poincare (t • b) 1).toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ
    let z : T.H := T.poincare (t • c) 1 ψ - ψ
    change _ + t⁻¹ • L z = _ + L (t⁻¹ • z)
    rw [map_smul]
  rw [heq]
  exact hsum

/-- Actual translation derivative along a real rescaling of a direction. -/
theorem translation_hasDerivAt_smul {T : QuantumTheory} (b : Space) (r : ℝ)
    (ψ d : T.H) (hb : HasDerivAt (fun t : ℝ => T.poincare (t • b) 1 ψ) d 0) :
    HasDerivAt (fun t : ℝ => T.poincare (t • (r • b)) 1 ψ) (r • d) 0 := by
  have ht : HasDerivAt (fun t : ℝ => t*r) r 0 := by
    simpa using (hasDerivAt_id (0:ℝ)).mul_const r
  have hb' : HasDerivAt (fun t : ℝ => T.poincare (t • b) 1 ψ) d ((0:ℝ)*r) := by
    rw [zero_mul]; exact hb
  simpa only [Function.comp_def,smul_smul] using hb'.scomp 0 ht

/-- Coordinate differentiability on the actual author domain implies
the derivative along every translation direction, with no uniform
operator-norm differentiability requirement. -/
theorem translation_hasDerivAt_sum {T : QuantumTheory} (h : IsWightman T)
    (b : Space) (ψ : T.domain) :
    HasDerivAt (fun t : ℝ => T.poincare (t • b) 1 ψ)
      (∑ μ : Fin 4, b μ • deriv (fun t : ℝ =>
        T.poincare (t • EuclideanSpace.single μ (1:ℝ)) 1 ψ) 0) 0 := by
  let e : Fin 4 → Space := fun μ => EuclideanSpace.single μ 1
  let d : Fin 4 → T.H := fun μ => deriv (fun t : ℝ => T.poincare (t • e μ) 1 ψ) 0
  have hm (μ : Fin 4) : HasDerivAt (fun t : ℝ => T.poincare (t • e μ) 1 ψ) (d μ) 0 :=
    (h.momentum_domain μ (ψ:T.H) ψ.property).hasDerivAt
  have hs (μ : Fin 4) : HasDerivAt (fun t : ℝ => T.poincare (t • (b μ • e μ)) 1 ψ)
      (b μ • d μ) 0 :=
    translation_hasDerivAt_smul (e μ) (b μ) ψ (d μ) (hm μ)
  have hab := translation_hasDerivAt_add h _ _ (ψ:T.H) _ _ (hs 0) (hs 1)
  have habc := translation_hasDerivAt_add h _ _ (ψ:T.H) _ _ hab (hs 2)
  have hall := translation_hasDerivAt_add h _ _ (ψ:T.H) _ _ habc (hs 3)
  have hrep : b 0 • e 0 + b 1 • e 1 + b 2 • e 2 + b 3 • e 3 = b := by
    have hB := (EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr b
    simpa only [EuclideanSpace.basisFun_apply,EuclideanSpace.basisFun_repr,Fin.sum_univ_four,e] using hB
  rw [hrep] at hall
  change HasDerivAt (fun t : ℝ => T.poincare (t • b) 1 ψ) (∑ μ : Fin 4, b μ • d μ) 0
  rw [Fin.sum_univ_four]
  exact hall

end
end Paper

#print axioms Paper.translation_hasDerivAt_add
#print axioms Paper.translation_hasDerivAt_sum
