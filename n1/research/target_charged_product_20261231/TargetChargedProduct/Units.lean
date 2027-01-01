import TargetChargedProduct.Identity

/-! The limit of the physical coefficient matrix includes the fixed reference factors. -/

namespace TargetReconstruction.ShortTest.Charged
open MeasureTheory Filter Paper
open scoped Topology ComplexConjugate
noncomputable section

variable {r h β : ℕ → ℝ} {M E : ℕ → Plane}

theorem readout_limit {q : ℕ → ℕ}
    (hr : ∀ i, 0 < r i) (hh : ∀ i, 0 < h i)
    (prod : ∃ D : Plane, D.det ≠ 0 ∧
      Tendsto (normalizedProduct (converted r h M) β) atTop (𝓝 D))
    (tq : Tendsto q atTop atTop) (last : Tendsto (terminal h E ∘ q) atTop (𝓝 1)) :
    ∃ F : Plane, F.det ≠ 0 ∧ Tendsto (coordinates r h β M E ∘ q) atTop (𝓝 F) := by
  obtain ⟨D,hD,t⟩ := prod
  refine ⟨reference r h • D, ?_, ?_⟩
  · rw [Matrix.det_smul]
    exact mul_ne_zero (pow_ne_zero _ (ref_ne hr hh)) hD
  have e := (t.comp tq).mul last
  rw [mul_one] at e
  exact tendsto_const_nhds.smul e

theorem column_limit (hr : ∀ i, 0 < r i) (hh : ∀ i, 0 < h i) (hb : ∀ i, 0 < β i)
    (hA : ∀ i, (converted r h M i).det ≠ 0) {m : ℕ → ℝ}
    (hm : ∀ i, 0 < m i) (cost : Tendsto (drift β m) late (𝓝 0))
    (mix : Tendsto (comparison (converted r h M) m) late (𝓝 1))
    (last : Tendsto (terminal h E) atTop (𝓝 1)) :
    ∃ F : Plane, F.det ≠ 0 ∧ Tendsto (coordinates r h β M E) atTop (𝓝 F) ∧
      ∀ q, reading r M E q =
        (((r q)⁻¹ * β q : ℝ) : ℂ) • coordinates r h β M E q := by
  obtain ⟨F,e,t⟩ := readout_limit (q := id) (E := E) hr hh
    (normalized_limit hb hm hA cost mix) tendsto_id last
  exact ⟨F,e,t,literal_reading hr hh hb (raw_regular hA) E⟩

end
end TargetReconstruction.ShortTest.Charged
