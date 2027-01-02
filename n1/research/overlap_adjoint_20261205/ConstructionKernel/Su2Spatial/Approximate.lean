import Su2Spatial.Word

/-! A countable dense family works at every injective placement,
in every volume, with the same coupling and positive mass. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace Thermal.Su2Construction
open ActualFiniteSU2OverlapU01 OriginalMeasure OriginalMeasure.Occupied WardGram
attribute [local instance] slot_nonzero
set_option maxHeartbeats 700000
set_option maxRecDepth 4000

theorem patch_dense (I : Type) [Fintype I] (β m M : ℝ)
    (hm : 0 < m) (ht : m ≤ 1) (hM : 0 ≤ M) :
    ∃ D : Set ((I → SU2) → ℂ), D.Countable ∧
      (∀ c ∈ D, Measurable c ∧ ∀ x, ‖c x‖ ≤ M) ∧
      ∀ c : (I → SU2) → ℂ, Measurable c → (∀ x, ‖c x‖ ≤ M) →
        ∀ k : ℕ, ∀ ε : ℝ, 0 < ε → ∃ d ∈ D, ∀ r : FixedRegulator, r.beta = β →
          ∀ f : I → Link r.geometry.n, Function.Injective f → ∀ v : Fin k → CoverSlot,
            ‖testIntegral r m (patchWord r v f c) Set.univ -
              testIntegral r m (patchWord r v f d) Set.univ‖ < ε := by
  let ν := Measure.pi (fun _ : I => gaugeHaar)
  obtain ⟨D,hD,hb,ha⟩ := bounded_borel_dense ν M
  refine ⟨D,hD,hb,?_⟩
  intro c hc bc k ε hε
  obtain ⟨η,hη,hu⟩ := exists_pos_mul_lt hε ((1+2*M)*(Real.sqrt m⁻¹)^k)
  obtain ⟨δ,hδ,h⟩ := uniform_borel I β m hm ht η hη
  obtain ⟨d,hd,hL⟩ := ha c hc bc _ (mul_pos hη hδ)
  obtain ⟨hmd,bd⟩ := hb d hd
  let A := {y | η ≤ ‖c y - d y‖}
  have hA : MeasurableSet A := measurableSet_le measurable_const (hc.sub hmd).norm
  have hi := ((integral_of_bound (ν:=ν) hc bc).sub (integral_of_bound (ν:=ν) hmd bd)).norm
  have hs : ν.real A ≤ δ := by
    apply le_of_mul_le_mul_left _ hη
    apply le_trans _ hL.le
    exact mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall fun x => norm_nonneg _) hi η
  refine ⟨d,hd,?_⟩
  intro r hr f hf v
  apply lt_of_le_of_lt (patch_difference r m v f hm ht hη hc hmd bc bd)
  apply lt_of_le_of_lt _ hu
  rw [mul_right_comm (1+2*M),add_mul 1 (2*M) η,one_mul]
  exact mul_le_mul_of_nonneg_right
    (add_le_add_left (mul_le_mul_of_nonneg_left (h A hA hs r hr f hf).le (by positivity)) η)
    (by positivity)

end Thermal.Su2Construction
end
