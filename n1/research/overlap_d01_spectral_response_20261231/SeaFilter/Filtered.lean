import SeaFilter.Move

/-! Evaluate a general complex height coefficient on the original two bare rows and retain the order of the two slots. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaFilter

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01 ActualU2GWAlgebra
open SeaSpectator SeaRecords SeaFrames SeaFloor
open ActualU2GaugeMass ActualD01SpectralCharge ActualU2SpinReality ActualU2AdmittedSkew
open SeaHopping
open SeaTranslations
variable {n : ℕ} [NeZero n]

def insert (U : Config n) (i : Fin 4) (v : ℝ → ℂ) : Op n :=
  forward U i * filterOp U v

def rowMass (s : ActualU1ResidualStage) (i : Fin 4) (j : Slot s.reference.geometry.n)
    (v : ℝ → ℂ) (U : Field s) : ℂ :=
  (sea s U : ℂ) * (insert U i v * center U s.mass) j j

variable {s : ActualU1ResidualStage} (hs : 0 < s.rho)

include hs

theorem negative_row (i : Fin 4) (j : Slot s.reference.geometry.n) (v : ℝ → ℂ) (U : Field s) :
    rowMass s i j v U =
      -observed s (walkRow i j) (pairedFamily s (readRow s j)) (fun P => v P.2) U := by
  simp only [rowMass,insert,filterOp,observed,SeaSpectator.packet,SeaSpectator.support,
    charge_formula hs,pairedFamily,readRow,piece,← as_line,← forward_row,read_pair,
    Finset.mul_sum,Finset.sum_mul,mul_smul_comm,smul_mul_assoc,Matrix.sum_apply,
    Matrix.smul_apply,smul_eq_mul,← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [mul_assoc (forward U i)]
  ring

theorem row_measure (i : Fin 4) (j : Slot s.reference.geometry.n) {v : ℝ → ℂ}
    (hv : Measurable v) (bv : ∀ c, ‖v c‖ ≤ 1) :
    Integrable (rowMass s i j v) (links s) := by
  rw [funext (negative_row hs i j v)]
  exact (observed_integrable hs (walk_control i j) (paired_control (read_control j))
    (hv.comp measurable_snd) (M:=1) (fun _ _ _ _ => bv _)).neg

theorem row_value (i : Fin 4) (j : Slot s.reference.geometry.n) (v : ℝ → ℂ) :
    diagRead s (fun U => insert U i v) j =
      -value s (walkRow i j) (pairedFamily s (readRow s j)) (fun P => v P.2) := by
  have hz : (s.Z.re : ℂ) = s.Z := Complex.ext rfl (by rw [Complex.ofReal_im,stage_real])
  change ((∫ U, rowMass s i j v U ∂links s) / s.Z) = _
  simp_rw [negative_row hs]
  rw [integral_neg,neg_div,value,hz]

#print axioms XuGap.SeaFilter.insert
#print axioms XuGap.SeaFilter.rowMass
#print axioms XuGap.SeaFilter.negative_row
#print axioms XuGap.SeaFilter.row_measure
#print axioms XuGap.SeaFilter.row_value

end XuGap.SeaFilter
