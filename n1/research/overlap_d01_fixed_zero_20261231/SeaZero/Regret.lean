import SeaZero.Optimal

/-! Sharp continuity estimate for excess risk. The two mass terms cancel, leaving a single disk bound. -/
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
def excess (s : ActualU1ResidualStage) (x : Site s.reference.geometry.n) (i l : Fin 4)
    (a b : Fin 3) (m : MeasurableSpace (SU2 × ℝ)) (q : Test) :=
  mistakes s a b q - (amplitude s / 2 - recovered s x i l a b m) / 2

theorem excess_bound (E F P Q D : ℝ) (he : |P - Q| ≤ D)
    (hf : |(P - 2 * E) - (Q - 2 * F)| ≤ D) : |E - F| ≤ D := by
  rw [abs_le] at he hf ⊢
  constructor <;> linarith

theorem uniform_excess :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ j in atTop, ∀ m : MeasurableSpace (SU2 × ℝ),
      m ≤ Prod.instMeasurableSpace → ∀ q : Test, Measurable[m] q → binary q →
      |excess (stage r j) x i l a b m q - (lost r a b q - optimum r a b m)| ≤ grid j * K := by
  obtain ⟨K,hK,t⟩ := disk_linear r a b
  refine ⟨K,hK,?_⟩
  filter_upwards [t] with j h m hm q hq bq
  have hs := stage_rho r j
  haveI := product_finite hs a b
  haveI := edge_finite r a b
  have he := visible_dist hm (polarity_int hs a b) (polarity_integrable r a b) h
  rw [← reduced_best hs x i l a b hm] at he
  have hp := hq.mono hm le_rfl
  have v := h q hp (fun z => (binary_unit bq z).le)
  change ‖evaluate (stage r j) a b q - _‖ ≤ _ at v
  rw [evaluate_binary hs a b hp bq,
      binary_value r a b hp bq,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at v
  apply excess_bound _ _ _ _ _ he
  unfold optimum available excess
  convert v using 2
  ring

#print axioms XuGap.SeaZero.excess
#print axioms XuGap.SeaZero.excess_bound
#print axioms XuGap.SeaZero.uniform_excess

end XuGap.SeaZero
