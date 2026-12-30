import SeaChiral.Two

/-! Raw size and whole variation on every closed low window. No row-size assumption on the right. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaChiral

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
open SeaZero
open SeaRatio
open SeaMoment
open SeaLocal
open SeaIsotropy
variable (r : FixedRegulator) {ι : Type*} (I : Finset ι) (F : ι → Row r.geometry.n)
variable (U : r.gaugeConfig) {t D : ℝ}
variable (ht : 0 < t) (hu : t ≤ 1) {c : ℝ} (hc : c ∈ spectrumRows U)
variable {v w : ι → ℂ} (hv : ∑ i ∈ I, ‖v i‖^2 ≤ 1) (hw : ∑ i ∈ I, ‖w i‖^2 ≤ 1)
include ht hu hc hv hw


theorem low_cell {d m : ℝ} (hd : d^2 < 1) (lo : c^2 ≤ d^2) (hm : m ∈ Set.Icc 0 t) :
    ‖value r (synthesis I F v) (synthesis I F w) U m c‖ ≤
      reach t d * atHeight r I F U t c := by
  have e := two_rows r I F U ht hu hc hv hw le_rfl
    (size_squared r _ _ U ht hu hc hm)
  apply le_trans (le_mul_of_one_le_left (norm_nonneg _) (weight_inside ht hu hd lo))
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left e (Real.sqrt_nonneg _)

theorem low_path {d : ℝ} (hd : d^2 < 1) (lo : c^2 ≤ d^2)
    (N : ℕ) (q : ℕ → ℝ) (ord : Monotone q) (a : 0 ≤ q 0) (b : q N ≤ t) :
    length (fun m => value r (synthesis I F v) (synthesis I F w) U m c) N q ≤
      2 * (reach t d * atHeight r I F U t c) := by
  have e := variation_squared r (synthesis I F v) (synthesis I F w) U ht hu hc N q ord a b
  rw [mul_comm,← div_le_iff₀ (by norm_num : (0:ℝ) < 2)]
  apply le_trans (le_mul_of_one_le_left (div_nonneg (length_nonneg _ _ _) (by norm_num))
    (weight_inside ht hu hd lo))
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  apply two_rows r I F U ht hu hc hv hw (sub_le_self _ (zero_nn r U))
  rw [div_pow,div_le_iff₀ (by norm_num : (0:ℝ) < 2^2)]
  exact e.trans (le_of_eq (by ring))

#print axioms XuGap.SeaChiral.low_cell
#print axioms XuGap.SeaChiral.low_path

end XuGap.SeaChiral
