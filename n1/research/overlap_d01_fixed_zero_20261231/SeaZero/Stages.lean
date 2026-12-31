import SeaZero.Nodes
import XuGap.ActualU2OriginalDenominator

/-! One regulator and one scale. Positive interpolation nodes use its original spacing. At the endpoint we use the existing massless denominator theorem. -/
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

abbrev bare (r : FixedRegulator) := ActualU1ResidualStage.zeroRef r

def stage (r : FixedRegulator) (j : ℕ) : ActualU1ResidualStage where
  reference := r
  rho := grid j / r.spacing
  rho_nonneg := div_nonneg (grid_pos j).le r.spacing_pos.le
  mass_le_one := by
    rw [mul_div_cancel₀ _ r.spacing_pos.ne']
    exact grid_le j

theorem stage_rho (j : ℕ) : 0 < (stage r j).rho :=
  div_pos (grid_pos j) r.spacing_pos

theorem stage_mass (j : ℕ) : (stage r j).mass = grid j :=
  mul_div_cancel₀ _ r.spacing_pos.ne'

theorem bare_mass : (bare r).mass = 0 := mul_zero _

theorem bare_Z : (bare r).Z = actualU1VacuumDenominator r := by
  rw [ActualU1ResidualStage.Z,bare_mass]
  rfl

theorem bare_pos : 0 < (bare r).Z.re := by
  rw [bare_Z]
  exact actualU2_original_denominator_positive r

theorem bare_nonneg (U : r.gaugeConfig) : 0 ≤ sea (bare r) U := by
  rw [sea,bare_mass]
  have t := actualU2_original_vacuum_weight_re_nonneg r U
  rw [Complex.re_ofReal_mul] at t
  exact t

theorem stage_control {f : Family (bare r)} {A : ℝ}
    (hf : Controlled (stage r 0) f A) (j : ℕ) : Controlled (stage r j) f A :=
  ⟨hf.meas, fun U h => hf.bound U (stage_active _ (stage_rho r 0) h.1)⟩

theorem approach_mass : Tendsto (fun j => (stage r j).mass) atTop (𝓝 0) := by
  simp_rw [stage_mass, grid]
  exact tendsto_inv_atTop_zero.comp
    (tendsto_atTop_add_const_right _ (1:ℝ) tendsto_natCast_atTop_atTop)

#print axioms XuGap.SeaZero.bare
#print axioms XuGap.SeaZero.stage
#print axioms XuGap.SeaZero.stage_rho
#print axioms XuGap.SeaZero.stage_mass
#print axioms XuGap.SeaZero.bare_mass
#print axioms XuGap.SeaZero.bare_Z
#print axioms XuGap.SeaZero.bare_pos
#print axioms XuGap.SeaZero.bare_nonneg
#print axioms XuGap.SeaZero.stage_control
#print axioms XuGap.SeaZero.approach_mass

end XuGap.SeaZero
