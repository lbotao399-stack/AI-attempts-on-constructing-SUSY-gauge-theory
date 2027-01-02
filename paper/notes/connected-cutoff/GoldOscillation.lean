import GoldGauge

/-! # Uniform control of a retained positive reading by its own integral

Only the final kernel enters the bound. In particular there is no
product of constants from the microscopic depth down to the window.
-/
set_option synthInstance.maxSize 8000
set_option maxRecDepth 6000
namespace Paper.Occupied
open YM YM.CF YM.CF.Vale YM.Lattice YM.Wilson MeasureTheory Filter ConnectedCutoff
open YM.CF.Cube YM.CF.Skye YM.CF.Scree
open scoped Matrix.Norms.L2Operator ComplexOrder
noncomputable section

section
variable {H : Gauge} {a b : Side} (T : RG.StepData a b) (β : ℝ) {D : ℝ}
    (hD : |β*T.kernel.penalty| ≤ D)
include hD

theorem transition_oscillation (U : Config H b) (V W : Config H a) :
    T.density β U V ≤ Real.exp (2 * D * Fintype.card (Edge (Site a))) * T.density β U W := by
  have h (x y : H.El) :
      T.penaltyWeight β x ≤ Real.exp (2*D) * T.penaltyWeight β y := by
    have hxy : |H.price x - H.price y| ≤ 2 := by
      rw [abs_le]
      constructor <;> linarith [(H.price_range x).1,(H.price_range x).2,
        (H.price_range y).1,(H.price_range y).2]
    rw [RG.StepData.penaltyWeight,RG.StepData.penaltyWeight,← Real.exp_add,Real.exp_le_exp,
      ← sub_le_iff_le_add,← mul_sub]
    apply (le_abs_self _).trans
    rw [abs_mul,neg_mul,abs_neg,mul_comm (2:ℝ)]
    exact mul_le_mul hD hxy (abs_nonneg _) ((abs_nonneg _).trans hD)
  rw [RG.StepData.density,RG.StepData.density,Finset.mul_sum]
  refine Finset.sum_le_sum fun t _ => ?_
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (T.likelihood_pos U t)
  let Q := T.prediction U t
  rw [RG.StepData.noise,RG.StepData.noise,mul_comm (2*D),Real.exp_nat_mul,
    ← Finset.card_univ,← Finset.prod_const,← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod (fun e _ => ?_) (fun e _ => ?_)
  · exact mul_nonneg (inv_pos.mpr (T.penaltyZ_pos β)).le (Real.exp_pos _).le
  · rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (h _ _) (inv_pos.mpr (T.penaltyZ_pos β)).le

theorem transition_range (hp : T.IsKernel β H) (U : Config H b) (V : Config H a) :
    let A := Real.exp (2 * D * Fintype.card (Edge (Site a)))
    T.density β U V ≤ A ∧ 1 ≤ A * T.density β U V := by
  intro A
  have hi := hp.integrable U
  have h₁ := integral_mono (μ:=prior H a) (integrable_const (T.density β U V))
    (hi.const_mul A) (fun W => transition_oscillation T β hD U V W)
  have h₂ := integral_mono hi (integrable_const (A * T.density β U V))
    (fun W => transition_oscillation T β hD U W V)
  rw [integral_const,probReal_univ,one_smul,integral_const_mul,hp.total,mul_one] at h₁
  rw [hp.total,integral_const,probReal_univ,one_smul] at h₂
  exact ⟨h₁,h₂⟩
end

private theorem norm_of_nonnegative {X : Type} [MeasurableSpace X] {μ : Measure X} {f : X → ℂ}
    (h : ∀ x, 0 ≤ f x) : ‖∫ x, f x ∂μ‖ = ∫ x, ‖f x‖ ∂μ := by
  have he : (∫ x, f x ∂μ) = ((∫ x, ‖f x‖ ∂μ : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    exact integral_congr_ae (ae_of_all _ fun x => Complex.eq_coe_norm_of_nonneg (h x))
  rw [he,Complex.norm_real,Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]

private theorem averaged_range {X : Type} [MeasurableSpace X] {μ : Measure X} {f : X → ℂ}
    {p : X → ℝ} {A : ℝ} (hf : Integrable f μ) (hn : ∀ x, 0 ≤ f x)
    (hm : Measurable p) (hp : ∀ x, 0 ≤ p x) (ha : ∀ x, p x ≤ A ∧ 1 ≤ A * p x) :
    ‖∫ x, p x • f x ∂μ‖ ≤ A * ‖∫ x, f x ∂μ‖ ∧
      ‖∫ x, f x ∂μ‖ ≤ A * ‖∫ x, p x • f x ∂μ‖ := by
  have hi : Integrable (fun x => p x • f x) μ :=
    hf.bdd_smul A hm.aestronglyMeasurable
      (ae_of_all _ fun x => (Real.norm_of_nonneg (hp x)).le.trans (ha x).1)
  have ht (x : X) : 0 ≤ p x • f x := by
    rw [Complex.real_smul]
    exact mul_nonneg (Complex.zero_le_real.mpr (hp x)) (hn x)
  rw [norm_of_nonnegative ht,norm_of_nonnegative hn,← integral_const_mul,← integral_const_mul]
  constructor
  · refine integral_mono hi.norm (hf.norm.const_mul _) fun x => ?_
    change ‖p x • f x‖ ≤ A * ‖f x‖
    rw [norm_smul,Real.norm_of_nonneg (hp x)]
    exact mul_le_mul_of_nonneg_right (ha x).1 (norm_nonneg _)
  · refine integral_mono hf.norm (hi.norm.const_mul _) fun x => ?_
    change ‖f x‖ ≤ A * ‖p x • f x‖
    rw [norm_smul,Real.norm_of_nonneg (hp x),← mul_assoc]
    exact le_mul_of_one_le_left (norm_nonneg _) (ha x).2

private theorem partial_kernel_meas {X Y Z : Type}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    {f : X × Y → ℝ} (hf : Measurable f) (y : Y) :
    Measurable (fun t : X × Z => f (t.1,y)) :=
  hf.comp (measurable_fst.prodMk measurable_const)

theorem pushContraction_range {a b : Side} (T : RG.StepData (More a) (More b))
    (β : ℝ) (hp : T.IsKernel β SU.group) {D : ℝ} (hD : |β*T.kernel.penalty| ≤ D)
    {f : Orbit b → ℂ} (hf : Integrable f (city _)) (hn : ∀ u, 0 ≤ f u) (s : Orbit a) :
    let A := Real.exp (2 * D * Fintype.card (Edge (Site (More a))))
    ‖pushContraction T β f s‖ ≤ A * ‖∫ u, f u ∂city _‖ ∧
    ‖∫ u, f u ∂city _‖ ≤ A * ‖pushContraction T β f s‖ :=
  averaged_range hf hn (partial_kernel_meas (Z:=Ids b) hp.meas s.1)
    (fun u => hp.positive u.1 s.1) (fun u => transition_range T β hD hp u.1 s.1)

variable {K : Pressure.Teller SU.group} {R : RG.Patch}
    {L : Precision.ChartRatio SU.group} {W : Hom.Postal}
    (G : Gold K R L W) (m B : Side) (β : ℕ → ℝ) (i : ℕ)
theorem goldPush_range {D : ℝ} (hD : |β (i+1)*K.bind.penalty| ≤ D) (d lag : ℕ)
    {f : Orbit (cell m B R.L (i+(d+1))) → ℂ} (hf : Integrable f (city _))
    (hn : ∀ u, 0 ≤ f u) (s : Orbit (cell m B R.L i)) :
    let A := Real.exp (2 * D * Fintype.card (Edge (Site (More (cell m B R.L i)))))
    ‖goldPush G m B β i (d+1) lag f s‖ ≤ A * ‖∫ u, f u ∂city _‖ ∧
    ‖∫ u, f u ∂city _‖ ≤ A * ‖goldPush G m B β i (d+1) lag f s‖ := by
  induction d generalizing lag with
  | zero => exact pushContraction_range _ _ (gold_kernel G m B β i lag) hD hf hn s
  | succ d ih =>
    have hp := gold_kernel G m B β (i+(d+1)) lag
    obtain ⟨hi,he⟩ := pushContraction_balance _ _ hp hf
    have h := ih (lag+1) hi (pushContraction_nonneg _ _ _ (ae_of_all _ hn))
    rw [he] at h
    exact h

end
end Paper.Occupied
