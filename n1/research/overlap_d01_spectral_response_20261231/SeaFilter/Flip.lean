import SeaFilter.Reflected

/-! Averaging the sign-reversed axis conjugates the coefficient and the individual filtered trace. -/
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
variable {n : ℕ} [NeZero n] {U : Config n} {β m : ℝ} (h : Active β U m)

def dual (v : ℝ → ℂ) (c : ℝ) : ℂ := conj (v c)

include h in
theorem blocks (A : Op n) (v : ℝ → ℂ) :
    Matrix.trace (A * filterOp U v * center U m) =
      ∑ c ∈ spectrumRows U, v c * Matrix.trace (A * block U m c) := by
  simp only [filterOp,Finset.mul_sum,Finset.sum_mul,mul_smul_comm,smul_mul_assoc,
    Matrix.trace_sum,Matrix.trace_smul,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro c _
  rw [mul_assoc,(height_commutes (energy_center h) c).eq,block]

include h in
theorem flip_blocks (i : Fin 4) (v : ℝ → ℂ) :
    conj (Matrix.trace (insert U i (dual v) * center U m)) =
      Matrix.trace (-star (forward U i) * filterOp U v * center U m) := by
  rw [insert,blocks h,blocks h,map_sum]
  apply Finset.sum_congr rfl
  intro c _
  rw [map_mul,dual,starRingEnd_self_apply,neg_mul,Matrix.trace_neg,
    back_on_block h,neg_neg,Complex.star_def]

theorem mirror_insert (V : Config n) (i : Fin 4) (v : ℝ → ℂ) :
    (reflection i).basis.actOp (insert V i v) =
      -star (forward ((reflection i).move V) i) * filterOp ((reflection i).move V) v := by
  rw [insert,map_mul,move_filter]
  exact congrArg (· * filterOp ((reflection i).move V) v) (mirror_back V i)

variable {s : ActualU1ResidualStage} (hs : 0 < s.rho)
include hs

theorem flip_trace (i : Fin 4) (v : ℝ → ℂ) :
    (∫ U, conj (ft s i (dual v) U) ∂links s) / s.Z =
      traceRead s (fun U => insert U i v) := by
  have a := trace_exchange hs (reflection i) (fun U => insert U i v)
    (fun U => -star (forward U i) * filterOp U v) (fun U => mirror_insert U i v)
  refine Eq.trans ?_ a
  apply congrArg (· / s.Z)
  apply integral_congr_ae
  filter_upwards with U
  by_cases h0 : sea s U = 0
  · simp [ft,h0]
  rw [ft,map_mul,Complex.conj_ofReal,flip_blocks (sea_active s hs h0)]

theorem unfiltered : common s (fun _ => 1) = (amplitude s : ℂ) := by
  have e (V : Field s) : insert V 0 (fun _ => 1) = forward V 0 := by
    simp only [insert,filterOp,one_smul,spectral_partition,mul_one]
  rw [common,fixedSlot,funext e,read_singlet hs,negative_real hs,neg_neg]

#print axioms XuGap.SeaFilter.dual
#print axioms XuGap.SeaFilter.blocks
#print axioms XuGap.SeaFilter.flip_blocks
#print axioms XuGap.SeaFilter.mirror_insert
#print axioms XuGap.SeaFilter.flip_trace
#print axioms XuGap.SeaFilter.unfiltered

end XuGap.SeaFilter
