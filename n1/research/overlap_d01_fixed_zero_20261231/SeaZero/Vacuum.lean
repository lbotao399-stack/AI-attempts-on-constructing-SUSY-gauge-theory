import SeaZero.Transfer

/-! Continuous original denominator and exact polynomial reconstruction of the unnormalised vacuum, with the physical partition function at zero. -/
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
variable (r : FixedRegulator)

def weighted (m : ℝ) (U : r.gaugeConfig) :=
  (gaugeDensity r.beta U : ℂ) * vacuum U m

def volume (m : ℝ) : ℝ :=
  (denominator (n:=r.geometry.n) r.beta m).re

theorem weighted_degree (U : r.gaugeConfig) :
    DegreeBound (slotCount r.geometry.n/2) (fun m => weighted r m U) :=
  multiple_deg _ (vacuum_deg U)

theorem weighted_integrable (j : ℕ) : Integrable (weighted r (grid j)) (links (bare r)) := by
  have h := residual_vacuum_integrable (stage r j)
  rw [stage_mass] at h
  exact h

theorem denominator_grid (m : ℝ) : denominator (n:=r.geometry.n) r.beta m =
    ∑ i : Fin (slotCount r.geometry.n/2+1),
      factor _ i m * (stage r i.val).Z := by
  have h := interpolate_integral (weighted_degree r) (weighted_integrable r) m
  simp only [ActualU1ResidualStage.Z, stage_mass]
  exact h

theorem denominator_continuous :
    Continuous (fun m => denominator (n:=r.geometry.n) r.beta m) :=
  interpolate_continuous (weighted_degree r) (weighted_integrable r)

theorem volume_continuous : Continuous (volume r) :=
  Complex.continuous_re.comp (denominator_continuous r)

theorem volume_stage (j : ℕ) : volume r (grid j) = (stage r j).Z.re := by
  rw [ActualU1ResidualStage.Z, stage_mass]
  rfl

theorem volume_bare : volume r 0 = (bare r).Z.re := by
  rw [ActualU1ResidualStage.Z, bare_mass]
  rfl

theorem volume_pos : 0 < volume r 0 := (volume_bare r).symm ▸ bare_pos r

theorem grid_limit : Tendsto grid atTop (𝓝 0) := by
  unfold grid
  exact tendsto_inv_atTop_zero.comp
    (tendsto_atTop_add_const_right _ (1:ℝ) tendsto_natCast_atTop_atTop)

#print axioms XuGap.SeaZero.weighted
#print axioms XuGap.SeaZero.volume
#print axioms XuGap.SeaZero.weighted_degree
#print axioms XuGap.SeaZero.weighted_integrable
#print axioms XuGap.SeaZero.denominator_grid
#print axioms XuGap.SeaZero.denominator_continuous
#print axioms XuGap.SeaZero.volume_continuous
#print axioms XuGap.SeaZero.volume_stage
#print axioms XuGap.SeaZero.volume_bare
#print axioms XuGap.SeaZero.volume_pos
#print axioms XuGap.SeaZero.grid_limit

end XuGap.SeaZero
