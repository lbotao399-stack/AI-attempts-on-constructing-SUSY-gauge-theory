import SeaLocal.Packet

/-! Borel extraction of each moving atom at every mass. Interpolation is used for measurability only. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaLocal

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
variable (r : FixedRegulator) (j k : Slot r.geometry.n)

def tag (x : ℝ) : Spectator (bare r) :=
  SeaSpectator.coefficient (spectrumRows (n:=r.geometry.n)) (entry r j k x)

theorem tag_grid (i : ℕ) : Measurable (tag r j k (grid i)) := by
  rw [← stage_mass r i]
  exact diagonal (actual_chart (stage_rho r i) (read_control (s:=stage r i) j).meas
    (paired_control (read_control (s:=stage r i) k)).meas)

theorem tag_degree (z : r.gaugeConfig × ℝ) :
    DegreeBound (depth r) (fun m => tag r j k m z) := by
  by_cases e : z.2 ∈ spectrumRows z.1
  · simp only [tag,SeaSpectator.coefficient,if_pos e]
    exact atom_deg r _ _ _ _
  simp only [tag,SeaSpectator.coefficient,if_neg e]
  exact constant_deg _ _

theorem measurable_tag (x : ℝ) : Measurable (tag r j k x) := by
  rw [interpolation_eq (F:=tag r j k) (tag_degree r j k) x]
  simp only [Finset.sum_apply, show (∑ i : Fin (depth r + 1),
      fun z => factor (depth r) i x * tag r j k (grid i.val) z) =
      fun z => ∑ i : Fin (depth r + 1), factor (depth r) i x * tag r j k (grid i.val) z
    by funext z;rw [Finset.sum_apply]]
  exact Finset.measurable_sum _ (fun i _ => measurable_const.mul (tag_grid r j k i.val))

theorem tag_atom (x : ℝ) (U : r.gaugeConfig) {c : ℝ} (hc : c ∈ spectrumRows U) :
    tag r j k x (U,c) = entry r j k x U c := if_pos hc

def read (m : ℝ) (q : Spectator (bare r)) (U : r.gaugeConfig) : ℂ :=
  ∑ c ∈ spectrumRows U, q (U,c) * entry r j k m U c

theorem read_integrable {q : Spectator (bare r)} {B : ℝ}
    (hq : Measurable q) (bq : ∀ z, ‖q z‖ ≤ B) (m : ℝ) :
    Integrable (read r j k m q) (linkMeasure r.geometry.n) :=
  tested_integrable (r:=r) (f:=readRow (bare r) j)
    (w:=pairedFamily (bare r) (readRow (bare r) k))
    (read_control (s:=stage r 0) j) (paired_control (read_control (s:=stage r 0) k)) hq bq m

#print axioms XuGap.SeaLocal.tag
#print axioms XuGap.SeaLocal.tag_grid
#print axioms XuGap.SeaLocal.tag_degree
#print axioms XuGap.SeaLocal.measurable_tag
#print axioms XuGap.SeaLocal.tag_atom
#print axioms XuGap.SeaLocal.read
#print axioms XuGap.SeaLocal.read_integrable

end XuGap.SeaLocal
