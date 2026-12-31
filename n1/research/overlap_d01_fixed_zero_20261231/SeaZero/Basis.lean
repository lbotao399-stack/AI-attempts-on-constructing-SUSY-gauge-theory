import SeaZero.Read

/-! The fixed positive nodes have positive partition functions. The signed normalized coordinates reconstruct the exact joint reading. -/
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
variable {r : FixedRegulator} {f w : Family (bare r)} {q : Spectator (bare r)} {A B M : ℝ}
  (hf : Controlled (stage r 0) f A) (hw : Controlled (stage r 0) w B)
  (hq : Measurable q) (bq : ∀ x, ‖q x‖ ≤ M)

include hf hw bq

theorem grid_bound (j : ℕ) :
    ‖value (stage r j) f w q‖ ≤ M * readTV (stage r j) f w :=
  value_bound (stage_rho r j) (stage_control r hf j)
    (stage_control r hw j) (fun U _ c _ => bq (U,c))

include hq

theorem grid_integrable (j : ℕ) : Integrable (tested r f w q (grid j)) (links (bare r)) := by
  rw [test_stage]
  exact observed_integrable (stage_rho r j) (stage_control r hf j)
    (stage_control r hw j) hq (M:=M) (fun U _ c _ => bq (U,c))

theorem tested_integrable (m : ℝ) :
    Integrable (tested r f w q m) (links (bare r)) :=
  interpolate_integrable (test_deg r f w q) (grid_integrable hf hw hq bq) m

def coordinate (r : FixedRegulator) (i : Fin (depth r+1)) (m : ℝ) : ℂ :=
  factor _ i m * ((stage r i.val).Z.re : ℂ) / (volume r m : ℂ)

theorem score_coordinates (m : ℝ) :
    score r f w q m = ∑ i : Fin (depth r+1),
      coordinate r i m * value (stage r i.val) f w q := by
  refine (congrArg (fun z : ℂ => z / (volume r m : ℂ))
    (interpolate_integral (test_deg r f w q) (grid_integrable hf hw hq bq) m)).trans ?_
  dsimp only
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hp : ((stage r i.val).Z.re : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (stage_positive _ (stage_rho r _)).ne'
  rw [test_stage,coordinate,value,div_mul_eq_mul_div,mul_assoc,
    mul_div_cancel₀ _ hp]
  rfl

#print axioms XuGap.SeaZero.grid_bound
#print axioms XuGap.SeaZero.grid_integrable
#print axioms XuGap.SeaZero.tested_integrable
#print axioms XuGap.SeaZero.coordinate
#print axioms XuGap.SeaZero.score_coordinates

end XuGap.SeaZero
