import SeaZero.Continuum

/-! Simultaneous control for the measured record and a moving classifier, with no dependence on the chosen subalgebra. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaZero

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01 ActualU2GWAlgebra
open SeaSpectator SeaRecords SeaFrames SeaFloor
open ActualU2GaugeMass ActualD01SpectralCharge ActualU2SpinReality ActualU2AdmittedSkew
open SeaHopping
open SeaTranslations
open SeaFilter
open SeaWidths SeaGeometry
open SeaEndpoint
variable (r : FixedRegulator) (x : Site r.geometry.n) (i l : Fin 4) (a b : Fin 3)
theorem all_reports :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ t in 𝓝 (0 : ℝ), ∀ (ht : 0 < t) (hu : t ≤ 1),
      ∀ m : MeasurableSpace (SU2 × ℝ), m ≤ Prod.instMeasurableSpace →
      |recovered (tuned r t ht hu) x i l a b m - available r a b m| ≤ t * K ∧
      ∀ q : Test, Measurable[m] q → binary q →
      |excess (tuned r t ht hu) x i l a b m q - (lost r a b q - optimum r a b m)| ≤ t * K := by
  obtain ⟨K,hK,e⟩ := disk_all r a b
  refine ⟨K,hK,?_⟩
  filter_upwards [e] with t h ht hu m hm
  have hs := tuned_rho r t ht hu
  haveI := product_finite hs a b
  haveI := edge_finite r a b
  have he := visible_dist hm (polarity_int hs a b) (polarity_integrable r a b) (h ht hu)
  rw [← reduced_best hs x i l a b hm] at he
  refine ⟨he,?_⟩
  intro q hq bq
  have hp := hq.mono hm le_rfl
  have v := h ht hu q hp (fun z => (binary_unit bq z).le)
  change ‖evaluate (tuned r t ht hu) a b q - _‖ ≤ _ at v
  rw [evaluate_binary hs a b hp bq,binary_value r a b hp bq,
    ← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at v
  apply excess_bound _ _ _ _ _ he
  unfold optimum available excess
  convert v using 2
  ring

theorem transfer_perfect :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ t in 𝓝 (0 : ℝ), ∀ (ht : 0 < t) (hu : t ≤ 1),
      ∀ m : MeasurableSpace (SU2 × ℝ), m ≤ Prod.instMeasurableSpace →
      ∀ q : Test, Measurable[m] q → binary q →
      excess (tuned r t ht hu) x i l a b m q = 0 →
      lost r a b q ≤ optimum r a b m + t * K := by
  obtain ⟨K,hK,e⟩ := all_reports r x i l a b
  refine ⟨K,hK,?_⟩
  filter_upwards [e] with t h ht hu m hm q hq bq opt
  have v := (h ht hu m hm).2 q hq bq
  rw [opt,zero_sub,abs_neg] at v
  linarith only [le_trans (le_abs_self _) v]

#print axioms XuGap.SeaZero.all_reports
#print axioms XuGap.SeaZero.transfer_perfect

end XuGap.SeaZero
