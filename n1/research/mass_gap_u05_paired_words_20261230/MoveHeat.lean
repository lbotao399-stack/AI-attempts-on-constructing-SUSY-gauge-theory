import PairedWords.MoveFrame

/-! All paired evolution factors, including both onsite pair sums, transform by the physical change of chart. -/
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

open LatticeMove
variable [NeZero n]
variable (τ : Move n)
variable {A : Type} [NormedRing A] [NormedAlgebra ℂ A] (F : Fermions (Slot n) A)

theorem initial_move : initial (transported τ F) = initial F := by
  unfold initial
  refine Fintype.sum_equiv τ.site _ _ fun x => ?_
  apply Finset.sum_congr rfl
  intro c _
  simp only [createPair,creation_at,removal_at,smul_mul_smul_comm,τ.sgn_sq,one_smul]
  rfl

theorem insertion_move : insertion (transported τ F) = insertion F := by
  unfold insertion
  refine Fintype.sum_equiv τ.site _ _ fun x => ?_
  apply Finset.sum_congr rfl
  intro c _
  simp only [massPair,creation_at,removal_at,smul_mul_smul_comm,τ.sgn_sq,one_smul]
  rfl

theorem quantize_move (H : Op n) : quantize (transported τ F) (τ.conj H) = quantize F H := by
  unfold quantize
  refine Fintype.sum_equiv τ.slot _ _ fun i =>
    Fintype.sum_equiv τ.slot _ _ fun j => ?_
  rw [creation_at,removal_at,τ.conj_apply,smul_mul_smul_comm,smul_smul]
  congr 1
  calc
    _ = (τ.sgn i.1 * τ.sgn i.1) * (τ.sgn j.1 * τ.sgn j.1) * H (τ.slot i) (τ.slot j) := by ring
    _ = _ := by rw [τ.sgn_sq,τ.sgn_sq,one_mul,one_mul]

variable [NormedAlgebra ℝ A]

theorem heat_move (U : Config n) (u m : ℝ) :
    heat (transported τ F) (wilsonH (τ.cfg U)) u m = heat F (wilsonH U) u m := by
  rw [heat,heat,initial_move,insertion_move,← τ.conj_H,quantize_move]

#print axioms PairedWords.initial_move
#print axioms PairedWords.insertion_move
#print axioms PairedWords.quantize_move
#print axioms PairedWords.heat_move

end PairedWords
end
