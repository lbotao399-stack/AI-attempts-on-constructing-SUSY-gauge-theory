import TargetChargedProduct.DriftExample

/-! A scalar law, even with the right running coupling, allows the other channel to collapse. -/

namespace TargetReconstruction.ShortTest.Charged
open MeasureTheory Filter Paper
open scoped Topology ComplexConjugate
noncomputable section

def exampleScales : Scales where
  r i := Real.exp (-(price i / slope))
  pos _ := Real.exp_pos _
  zero := Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (price_limit.atTop_div_const slope_pos)

theorem exact_slope (n : ℕ) : price n / logSize exampleScales n = slope := by
  change price n / Real.log (Real.exp (-(price n / slope)))⁻¹ = _
  rw [Real.log_inv,Real.log_exp,neg_neg]
  field_simp [slope_pos.ne',(price_pos n).ne']

theorem total_det (n : ℕ) :
    (steps exampleBlock 0 n).det = ((price n / price 0 : ℝ) : ℂ) := by
  rw [← telescoping (Nat.zero_le n)]
  induction n with
  | zero => simp [empty]
  | succ n ih =>
    rw [extend _ (Nat.zero_le n),Matrix.det_mul,ih,example_det,
      Finset.prod_Ico_succ_top (Nat.zero_le n),Complex.ofReal_mul]

theorem normalized_det (n : ℕ) :
    (normalizedProduct exampleBlock price n).det =
      (((price n)⁻¹ * (price 0)⁻¹ : ℝ) : ℂ) := by
  rw [normalizedProduct,Matrix.det_smul,total_det,Fintype.card_fin]
  push_cast
  have hp := Complex.ofReal_ne_zero.mpr (price_pos n).ne'
  field_simp

theorem collapse :
    Tendsto (fun n => (normalizedProduct exampleBlock price n).det) atTop (𝓝 0) := by
  have h := (price_limit.inv_tendsto_atTop).mul_const (price 0)⁻¹
  rw [zero_mul] at h
  simp_rw [normalized_det]
  exact_mod_cast (Complex.continuous_ofReal.tendsto _).comp h

theorem no_limit {q : ℕ → ℕ} (hq : Tendsto q atTop atTop) {D : Plane}
    (h : Tendsto (normalizedProduct exampleBlock price ∘ q) atTop (𝓝 D)) : D.det = 0 :=
  tendsto_nhds_unique (continuous_id.matrix_det.continuousAt.tendsto.comp h) (collapse.comp hq)

#print axioms TargetReconstruction.ShortTest.Charged.no_limit

end
end TargetReconstruction.ShortTest.Charged
