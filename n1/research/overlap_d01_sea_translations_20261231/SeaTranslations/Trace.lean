import SeaTranslations.MatrixRead

/-! A spin matrix for an axis interchange may mix Weyl rows. Comparison after summing is exact by invariance of trace. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaTranslations

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01 ActualU2GWAlgebra
open SeaSpectator SeaRecords SeaFrames SeaFloor
open ActualU2GaugeMass ActualD01SpectralCharge ActualU2SpinReality ActualU2AdmittedSkew
open SeaHopping
variable {n : ℕ} [NeZero n]

omit [NeZero n] in
theorem keep_trace (b : BasisMove n) (A : Op n) :
    Matrix.trace (b.actOp A) = Matrix.trace A := by
  change Matrix.trace (b.V * A * star b.V) = _
  rw [Matrix.trace_mul_comm,← mul_assoc,b.leftU,one_mul]

def traceRead (s : ActualU1ResidualStage) (B : Field s → Op s.reference.geometry.n) : ℂ :=
  (∫ U, (sea s U : ℂ) * Matrix.trace (B U * center U s.mass) ∂links s) / s.Z

variable {s : ActualU1ResidualStage} (hs : 0 < s.rho)
include hs

theorem trace_exchange (g : Symmetry s.reference.geometry.n)
    (B C : Field s → Op s.reference.geometry.n)
    (p : ∀ U, g.basis.actOp (B U) = C (g.move U)) :
    traceRead s C = traceRead s B := by
  unfold traceRead links
  rw [← g.law (fun U => (sea s U : ℂ) * Matrix.trace (C U * center U s.mass))]
  apply congrArg (· / s.Z)
  apply integral_congr_ae
  filter_upwards with U
  rw [sea_move]
  by_cases h : sea s U = 0
  · simp [h]
  rw [← center_move g (sea_active s hs h),← p,← map_mul,keep_trace]

theorem trace_sum (i : Fin 4) :
    traceRead s (fun U => forward U i) =
      ∑ j, diagRead s (fun U => forward U i) j := by
  have ok (j : Slot s.reference.geometry.n) :
      Integrable (fun U : Field s => (sea s U : ℂ) *
        (forward U i * center U s.mass) j j) (links s) := by
    have p := weight_ok hs (f:=walkRow i j) (w:=readRow s j) (walk_cont _ _) continuous_const
    unfold weight readRow at p
    simp only [← forward_row,read_pair] at p
    exact p
  simp only [traceRead,Matrix.trace,Matrix.diag_apply,Finset.mul_sum,diagRead]
  rw [integral_finset_sum Finset.univ (fun j _ => ok j),Finset.sum_div]

#print axioms XuGap.SeaTranslations.keep_trace
#print axioms XuGap.SeaTranslations.traceRead
#print axioms XuGap.SeaTranslations.trace_exchange
#print axioms XuGap.SeaTranslations.trace_sum

end XuGap.SeaTranslations
