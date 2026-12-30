import PairedWords.GaugeHop

/-! The trace of the clover with the physical generator transforms by the actual adjoint representation. -/
noncomputable section
namespace PairedWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function GoT MeasureTheory TwistedVacuum
open LatticeGap hiding Good
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualU1AdjointAlgebraU01
open XuGap.ActualU1GaugeContinuityU01 XuGap.ActualU1WilsonFrameU01
open LatticeDag.BoundsSplit LatticeDag.Ordered LatticeDag.Compact LatticeDag.Exchange
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
open LatticeMove
variable {n : ℕ} [NeZero n] (g : Site n → SU2) (U : Config n)

theorem real_ad (u : SU2) (a b : Fin 3) : star (adMatrix u a b) = adMatrix u a b :=
  Complex.conj_ofReal _

theorem generator_change (u : SU2) (a : Fin 3) :
    star (fundamental u) * physicalGenerator a * fundamental u =
      ∑ b, adMatrix u a b • physicalGenerator b := by
  have h := adjoint_expand u⁻¹ a
  change _ = ∑ b, adMatrix u⁻¹ b a • colorBasis b at h
  simp only [fund_inv,star_star,adjoint_inverse,Matrix.star_apply,real_ad] at h
  simp only [physicalGenerator,mul_smul_comm,smul_mul_assoc,h,Finset.smul_sum]
  exact Finset.sum_congr rfl fun j _ => smul_comm _ _ _

theorem curvature_change (u : SU2) (M : Mat2) (a : Fin 3) :
    traceReal (physicalGenerator a * (fundamental u * M * star (fundamental u))) =
      ∑ b, adjColor u a b * traceReal (physicalGenerator b * M) := by
  rw [traceReal,← mul_assoc,Matrix.trace_mul_comm,← mul_assoc,← mul_assoc,generator_change]
  simp only [Finset.sum_mul,smul_mul_assoc,Matrix.trace_sum,Matrix.trace_smul,
    Complex.re_sum,adMatrix,smul_eq_mul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,traceReal]

theorem curvature_gauge (x : Site n) (ρ σ : Fin 4) (a : Fin 3) :
    (curvatureCoord (gauge ∅ g U) x ρ σ a : ℂ) =
      ∑ b, adMatrix (g x) a b * (curvatureCoord U x ρ σ b : ℂ) := by
  simp only [curvatureCoord,gauge_clover,curvature_change,Finset.mul_sum,Complex.ofReal_sum,
    Complex.ofReal_mul,adMatrix]
  exact Finset.sum_congr rfl fun j _ => by ring

#print axioms PairedWords.real_ad
#print axioms PairedWords.generator_change
#print axioms PairedWords.curvature_change
#print axioms PairedWords.curvature_gauge

end PairedWords
end
