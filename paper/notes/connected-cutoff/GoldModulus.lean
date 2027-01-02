import GoldLipschitz

/-! # A modulus independent of microscopic depth

Earlier steps contract the absolute integral. The final likelihood
controls the numerator modulus and the relative vacuum variation.
-/
set_option synthInstance.maxSize 8000
set_option maxRecDepth 6000
namespace Paper.Occupied
open YM YM.CF YM.CF.Vale YM.Lattice YM.Wilson MeasureTheory Filter ConnectedCutoff
open YM.CF.Cube YM.CF.Skye YM.CF.Scree
open scoped Matrix.Norms.L2Operator ComplexOrder
noncomputable section

theorem gold_positive_integral {X : Type} [MeasurableSpace X] {μ : Measure X} {z : X → ℂ}
    (hn : ∀ x, 0 ≤ z x) : ‖∫ x, z x ∂μ‖ = ∫ x, ‖z x‖ ∂μ := by
  have he : (∫ x, z x ∂μ) = ((∫ x, ‖z x‖ ∂μ : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    exact integral_congr_ae (ae_of_all _ fun x => Complex.eq_coe_norm_of_nonneg (hn x))
  rw [he,Complex.norm_real,Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]

private theorem measurable_slice {X Y Z : Type}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    {f : X × Y → ℝ} (hf : Measurable f) (y : Y) :
    Measurable (fun t : X × Z => f (t.1,y)) :=
  hf.comp (measurable_fst.prodMk measurable_const)

section
variable {a b : Side} (T : RG.StepData (More a) (More b)) (β : ℝ)
    (hp : T.IsKernel β SU.group)
include hp

private theorem slice_integrable {f : Orbit b → ℂ} (hf : Integrable f (city _)) (s : Orbit a) :
    Integrable (fun u : Orbit b => T.density β u.1 s.1 • f u) (city b) := by
  obtain ⟨C,hC⟩ := hp.bound
  have hm : Measurable (fun u : Orbit b => T.density β u.1 s.1) :=
    measurable_slice (Z:=Ids b) hp.meas s.1
  exact hf.bdd_smul C hm.aestronglyMeasurable
    (ae_of_all _ fun u => (Real.norm_of_nonneg (hp.positive u.1 s.1)).le.trans (hC u.1 s.1))

theorem pushContraction_L1 {f : Orbit b → ℂ} (hf : Integrable f (city _)) :
    (∫ s, ‖pushContraction T β f s‖ ∂city _) ≤ ∫ u, ‖f u‖ ∂city _ := by
  let z := fun u => (‖f u‖ : ℂ)
  obtain ⟨hz,he⟩ := pushContraction_balance T β hp (show Integrable z (city _) from hf.norm.ofReal)
  have hn : ∀ s, 0 ≤ pushContraction T β z s :=
    pushContraction_nonneg T β _ (ae_of_all _ fun _ => Complex.zero_le_real.mpr (norm_nonneg _))
  have eq : (∫ s, ‖pushContraction T β z s‖ ∂city _) = ∫ u, ‖f u‖ ∂city _ := by
    rw [← gold_positive_integral hn,he]
    unfold z
    rw [integral_complex_ofReal,Complex.norm_real,Real.norm_of_nonneg
      (integral_nonneg fun _ => norm_nonneg _)]
  rw [← eq]
  refine integral_mono (pushContraction_balance T β hp hf).1.norm hz.norm fun s => ?_
  have ht : ∀ u : Orbit b, 0 ≤ T.density β u.1 s.1 • z u := by
    intro u
    rw [Complex.real_smul]
    exact mul_nonneg (Complex.zero_le_real.mpr (hp.positive _ _))
      (Complex.zero_le_real.mpr (norm_nonneg _))
  rw [pushContraction,pushContraction,gold_positive_integral ht]
  refine (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae (ae_of_all _ fun u => ?_))
  simp [z]

variable {D : ℝ} (hD : |β*T.kernel.penalty| ≤ D)
include hD

theorem pushContraction_lipschitz {f : Orbit b → ℂ} (hf : Integrable f (city _)) (s t : Orbit a) :
    let K := 2 * D * Fintype.card (Edge (Site (More a)))
    ‖pushContraction T β f s - pushContraction T β f t‖ ≤
      K * dist (readLinks s) (readLinks t) * Real.exp K * ∫ u, ‖f u‖ ∂city _ := by
  intro K
  have hs := slice_integrable T β hp hf s
  have ht := slice_integrable T β hp hf t
  rw [pushContraction,pushContraction,← integral_sub hs ht,← integral_const_mul]
  refine (norm_integral_le_integral_norm _).trans (integral_mono (hs.sub ht).norm
    (hf.norm.const_mul _) fun u => ?_)
  change ‖T.density β u.1 s.1 • f u - T.density β u.1 t.1 • f u‖ ≤ _
  rw [← sub_smul,norm_smul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (transition_lipschitz T β hD hp u.1
    (readLinks s) (readLinks t)) (norm_nonneg _)

theorem pushContraction_relative {z : Orbit b → ℂ} (hz : Integrable z (city _))
    (hn : ∀ u, 0 ≤ z u) (s t : Orbit a) :
    let K := 2 * D * Fintype.card (Edge (Site (More a)))
    ‖pushContraction T β z s‖ - ‖pushContraction T β z t‖ ≤
      K * dist (readLinks s) (readLinks t) * ‖pushContraction T β z s‖ := by
  intro K
  have hs := (slice_integrable T β hp hz s).norm
  have ht := (slice_integrable T β hp hz t).norm
  have ha (v : Orbit a) (u : Orbit b) : 0 ≤ T.density β u.1 v.1 • z u := by
    rw [Complex.real_smul]
    exact mul_nonneg (Complex.zero_le_real.mpr (hp.positive _ _)) (hn _)
  rw [pushContraction,pushContraction,gold_positive_integral (ha s),gold_positive_integral (ha t),
    ← integral_sub hs ht,← integral_const_mul]
  refine integral_mono (hs.sub ht) (hs.const_mul _) fun u => ?_
  change ‖T.density β u.1 s.1 • z u‖ - ‖T.density β u.1 t.1 • z u‖ ≤
    _ * ‖T.density β u.1 s.1 • z u‖
  rw [norm_smul,norm_smul,Real.norm_of_nonneg (hp.positive _ _),
    Real.norm_of_nonneg (hp.positive _ _),← sub_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (transition_difference T β hD u.1 (readLinks s) (readLinks t)) (norm_nonneg _)
end

variable {K : Pressure.Teller SU.group} {R : RG.Patch}
    {L : Precision.ChartRatio SU.group} {W : Hom.Postal}
    (G : Gold K R L W) (m B : Side) (β : ℕ → ℝ)
variable (i d : ℕ) {D : ℝ} (hD : |β (i+1)*K.bind.penalty| ≤ D)
include hD

theorem goldPush_lipschitz (lag : ℕ)
    {f : Orbit (cell m B R.L (i+(d+1))) → ℂ} (hf : Integrable f (city _))
    (s t : Orbit (cell m B R.L i)) :
    let A := 2 * D * Fintype.card (Edge (Site (More (cell m B R.L i))))
    ‖goldPush G m B β i (d+1) lag f s - goldPush G m B β i (d+1) lag f t‖ ≤
      A * dist (readLinks s) (readLinks t) * Real.exp A * ∫ u, ‖f u‖ ∂city _ := by
  induction d generalizing lag with
  | zero => exact pushContraction_lipschitz _ _ (gold_kernel G m B β i lag) hD hf s t
  | succ d ih =>
    have hp := gold_kernel G m B β (i+(d+1)) lag
    have hd := (abs_nonneg _).trans hD
    exact (ih (lag+1) (pushContraction_balance _ _ hp hf).1).trans
      (mul_le_mul_of_nonneg_left (pushContraction_L1 _ _ hp hf) (by positivity))

theorem goldPush_relative (lag : ℕ)
    {z : Orbit (cell m B R.L (i+(d+1))) → ℂ} (hz : Integrable z (city _))
    (hn : ∀ u, 0 ≤ z u) (s t : Orbit (cell m B R.L i)) :
    let A := 2 * D * Fintype.card (Edge (Site (More (cell m B R.L i))))
    ‖goldPush G m B β i (d+1) lag z s‖ - ‖goldPush G m B β i (d+1) lag z t‖ ≤
      A * dist (readLinks s) (readLinks t) * ‖goldPush G m B β i (d+1) lag z s‖ := by
  induction d generalizing lag with
  | zero => exact pushContraction_relative _ _ (gold_kernel G m B β i lag) hD hz hn s t
  | succ d ih =>
    have hp := gold_kernel G m B β (i+(d+1)) lag
    exact ih (lag+1) (pushContraction_balance _ _ hp hz).1
      (pushContraction_nonneg _ _ _ (ae_of_all _ hn))

end
end Paper.Occupied
