import GoldTest

/-! # Absolute estimate after any number of prescribed Gold steps -/
set_option synthInstance.maxSize 8000
set_option maxRecDepth 6000
namespace Paper.Occupied
open YM YM.CF YM.CF.Vale YM.Lattice YM.Wilson MeasureTheory Filter ConnectedCutoff
open YM.CF.Cube YM.CF.Skye YM.CF.Scree
open scoped Matrix.Norms.L2Operator ComplexOrder
noncomputable section
variable {K : Pressure.Teller SU.group} {R : RG.Patch}
    {L : Precision.ChartRatio SU.group} {W : Hom.Postal}
    (G : Gold K R L W) (m B : Side) (β : ℕ → ℝ)
variable (i d : ℕ)

/-- Compare f with the two equal diagonal entries 2|f| of the positive form. -/
theorem goldPush_absolute {D : ℝ} (hD : |β (i+1)*K.bind.penalty| ≤ D) (lag : ℕ)
    {f : Orbit (cell m B R.L (i+(d+1))) → ℂ} (hf : Integrable f (city _))
    (s : Orbit (cell m B R.L i)) :
    ‖goldPush G m B β i (d+1) lag f s‖ ≤
      Real.exp (2 * D * Fintype.card (Edge (Site (More (cell m B R.L i))))) *
      ∫ u, ‖f u‖ ∂city _ := by
  let z := fun u => ((2 * ‖f u‖ : ℝ) : ℂ)
  have hi : Integrable z (city _) := (hf.norm.const_mul 2).ofReal
  have hn : ∀ u, 0 ≤ z u := fun u => Complex.zero_le_real.mpr (by positivity)
  have hc : ∀ u, ChiralBound (z u) (f u) (z u) := by
    intro u
    refine ⟨hn u,hn u,?_⟩
    unfold z
    rw [Complex.norm_real,Real.norm_of_nonneg (by positivity)]
    exact le_of_eq (by ring)
  have h := (goldPush_chiral G m B β i (d+1) lag hi hf hi hc s).2.2
  have hu := (goldPush_range G m B β i hD d lag hi hn s).1
  have he : ‖∫ u, z u ∂city _‖ = 2 * ∫ u, ‖f u‖ ∂city _ := by
    unfold z
    rw [integral_complex_ofReal,integral_const_mul,Complex.norm_real,
      Real.norm_of_nonneg (mul_nonneg (by norm_num) (integral_nonneg fun _ => norm_nonneg _))]
  rw [he] at hu
  have hl : 2 * ‖goldPush G m B β i (d+1) lag f s‖ ≤
      ‖goldPush G m B β i (d+1) lag z s‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [mul_pow,sq (‖goldPush G m B β i (d+1) lag z s‖)]
    norm_num
    exact h
  linarith only [hl.trans hu]

end
end Paper.Occupied
