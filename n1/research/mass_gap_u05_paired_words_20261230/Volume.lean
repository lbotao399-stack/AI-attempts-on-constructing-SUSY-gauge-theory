import PairedWords.Alternating
import PairedWords.Orientation

/-! An ordered color triple is invariant for SU(2) even in odd degree. -/
noncomputable section
namespace PairedWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology MeasureTheory TwistedVacuum
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeContinuityU01
open scoped ComplexConjugate
open XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualMicroscopicRowsU01 XuGap.ActualU1WilsonFrameU01
open LatticeGap LatticeDag.Periodic
open XuGap.ActualU1AdjointAlgebraU01
open scoped Matrix Matrix.L2OpNorm
open XuGap.ActualU1BlockShiftU01
variable {n : ℕ} {a : Fin 4}
variable {A : Type} [NormedRing A] [NormedAlgebra ℂ A]
variable {f : Fin 3 → A} (h : ∀ i j, ac (f i) (f j) = 0)

def mix (M : Mat3) (f : Fin 3 → A) (j : Fin 3) := ∑ i, M i j • f i

theorem mix_expand (M : Mat3) (v : Fin 3 → A) :
    mix M v 0 * mix M v 1 * mix M v 2 =
      ∑ k, ∑ j, ∑ i, (M k 2 * (M j 1 * M i 0)) • wedge v i j k := by
  simp only [mix,wedge,Finset.sum_mul,Finset.mul_sum,mul_smul_comm,smul_mul_assoc,
    smul_smul,Finset.smul_sum]

include h

theorem volume (M : Mat3) :
    mix M f 0 * mix M f 1 * mix M f 2 = M.det • wedge f 0 1 2 := by
  rw [mix_expand,Matrix.det_fin_three]
  simp only [Fin.sum_univ_three,first_zero h,last_zero h,outside_zero h,smul_zero,
    zero_add,add_zero,swap_first h 2 1 0,swap_first h 2 0 1,swap_first h 1 0 2,
    swap_last h 1 2 0,swap_last h 0 2 1,neg_neg]
  module

theorem oriented_product (g : SU2) :
    mix (adMatrix g) f 0 * mix (adMatrix g) f 1 * mix (adMatrix g) f 2 =
      f 0 * f 1 * f 2 := by
  rw [volume h,det_ad,one_smul,wedge]

#print axioms PairedWords.mix
#print axioms PairedWords.mix_expand
#print axioms PairedWords.volume
#print axioms PairedWords.oriented_product

end PairedWords
end
