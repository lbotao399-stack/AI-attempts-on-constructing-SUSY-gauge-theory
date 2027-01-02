import Paper.GluinoGap

/-! # The real Gaussian with Lebesgue measure

All coordinates are integrated. In particular there is no omitted
tree determinant. The tree penalty is part of the matrix. -/

namespace Paper.Gaussian
open Matrix MeasureTheory
open scoped MatrixOrder Matrix.Norms.L2Operator
noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma unit_integral (ι : Type*) [Fintype ι] :
    (∫ x : ι → ℝ, Real.exp (-(x ⬝ᵥ x)/2)) = Real.sqrt (2*Real.pi)^Fintype.card ι := by
  have one (x : ι → ℝ) : -(x ⬝ᵥ x)/2 = ∑ i, -(1/2:ℝ)*x i^2 := by
    simp only [dotProduct,← Finset.mul_sum,pow_two]
    ring
  simp_rw [one,Real.exp_sum]
  have r := integral_fintype_prod_volume_eq_pow (ι:=ι) (fun t : ℝ => Real.exp (-(1/2:ℝ)*t^2))
  rw [r,integral_gaussian,show Real.pi/(1/2)=2*Real.pi by ring]

private lemma change_variables (B : Matrix ι ι ℝ) (p : 0<B.det) :
    (∫ x : ι → ℝ, Real.exp (-((B *ᵥ x) ⬝ᵥ (B *ᵥ x))/2)) =
    Real.sqrt (2*Real.pi)^Fintype.card ι/B.det := by
  let f (x : ι → ℝ) := Real.exp (-(x ⬝ᵥ x)/2)
  have hf : Continuous f := by unfold f dotProduct; fun_prop
  have t := integral_map (μ:=volume) (φ:=B.toLin')
    B.toLin'.continuous_of_finiteDimensional.aemeasurable hf.aestronglyMeasurable
  rw [Real.map_matrix_volume_pi_eq_smul_volume_pi p.ne',integral_smul_measure,
    ENNReal.toReal_ofReal (abs_nonneg _),abs_of_pos (inv_pos.mpr p),smul_eq_mul] at t
  change (∫ x, f (B.toLin' x)) = _
  rw [← t,inv_mul_eq_div]
  exact congrArg (· / B.det) (unit_integral ι)

/-- The dimension is the full real dimension, one coordinate per link and color. -/
theorem integral (A : Matrix ι ι ℝ) (h : A.PosDef) :
    Integrable (fun x : ι → ℝ => Real.exp (-(x ⬝ᵥ A *ᵥ x)/2)) ∧
    (∫ x : ι → ℝ, Real.exp (-(x ⬝ᵥ A *ᵥ x)/2)) =
      Real.sqrt (2*Real.pi)^Fintype.card ι/Real.sqrt A.det := by
  let B := CFC.sqrt A
  have d : B.det = Real.sqrt A.det := h.posSemidef.det_sqrt.trans RCLike.sqrt_real
  have r : 0 < Real.sqrt A.det := Real.sqrt_pos_of_pos h.det_pos
  have t := change_variables B (d.symm ▸ r)
  have s : Bᵀ = B := by
    have e : IsSelfAdjoint B := IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg A)
    ext i j
    have a := congrArg (fun M : Matrix ι ι ℝ => M i j) e
    simpa using a
  have e (x : ι → ℝ) : (B *ᵥ x) ⬝ᵥ (B *ᵥ x) = x ⬝ᵥ A *ᵥ x := by
    calc _ = x ⬝ᵥ Bᵀ *ᵥ (B *ᵥ x) := by rw [dotProduct_mulVec x Bᵀ,vecMul_transpose]
      _ = _ := by rw [s,mulVec_mulVec,CFC.sqrt_mul_sqrt_self A h.posSemidef.nonneg]
  simp_rw [e,d] at t
  refine ⟨?_,t⟩
  by_contra bad
  rw [integral_undef bad] at t
  exact (ne_of_gt (by positivity)) t.symm


omit [DecidableEq ι] in
/-- Restrict the quadratic form to real fields without doubling the dimension. -/
lemma real_part (K : Matrix ι ι ℂ) (x : ι → ℝ) :
    (star (fun i => (x i : ℂ)) ⬝ᵥ K *ᵥ (fun i => (x i : ℂ))).re =
      x ⬝ᵥ (K.map Complex.re) *ᵥ x := by
  simp [dotProduct,Matrix.mulVec,Complex.re_sum,Complex.mul_re]

open scoped ComplexOrder in
lemma positive {K : Matrix ι ι ℂ} (sym : Kᵀ=K) {c : ℝ} (hc : 0<c)
    (gap : HasGap c K) : (K.map Complex.re).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  constructor
  · ext i j
    have t : K j i=K i j := congrArg (fun A => A i j) sym
    simp [t]
  · intro x hx
    have nz : (fun i => (x i : ℂ)) ≠ 0 := by
      intro e
      apply hx
      ext i
      exact Complex.ofReal_eq_zero.mp (congrFun e i)
    rw [star_trivial,← real_part]
    refine lt_of_lt_of_le (mul_pos hc ?_) (gap _)
    rw [← sq,sq_eq]
    exact (Complex.lt_def.mp (Matrix.dotProduct_star_self_pos_iff.mpr nz)).1

/-- A complex determinant logarithm supplies the real logarithm for the
Lebesgue integral. No logarithm branch has to be selected. -/
theorem evaluate {K : Matrix ι ι ℂ} (sym : Kᵀ=K) (r : ∀ i j, (K i j).im=0)
    {c : ℝ} (hc : 0<c) (gap : HasGap c K) {z : ℂ} (hz : K.det=Complex.exp z) :
    Integrable (fun x : ι → ℝ => Real.exp (-(x ⬝ᵥ (K.map Complex.re) *ᵥ x)/2)) ∧
    (∫ x : ι → ℝ, Real.exp (-(x ⬝ᵥ (K.map Complex.re) *ᵥ x)/2)) =
      Real.sqrt (2*Real.pi)^Fintype.card ι * Real.exp (-(z.re/2)) := by
  have p := positive sym hc gap
  have e : Complex.ofRealHom.mapMatrix (K.map Complex.re) = K := by
    ext i j
    exact Complex.ext rfl (r i j).symm
  have d : (K.map Complex.re).det=Real.exp z.re := by
    have a : (((K.map Complex.re).det:ℝ):ℂ)=Complex.exp z :=
      (Complex.ofRealHom.map_det _).trans ((congrArg Matrix.det e).trans hz)
    have t := congrArg norm a
    rwa [Complex.norm_exp,Complex.norm_of_nonneg p.det_pos.le] at t
  obtain ⟨a,b⟩ := integral _ p
  rw [b,d,← Real.exp_half,Real.exp_neg,div_eq_mul_inv]
  exact ⟨a,rfl⟩

end
end Paper.Gaussian
