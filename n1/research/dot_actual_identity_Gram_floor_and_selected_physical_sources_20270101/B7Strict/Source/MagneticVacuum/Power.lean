import MagneticVacuum.Seam

/-! A power on one colour row suffices. No single direction is assumed antiperiodic on all colours. -/

noncomputable section
set_option maxHeartbeats 3000000
open Filter Topology MeasureTheory LatticeGap
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1WilsonFrameU01
open XuGap.ActualU1BlockShiftU01 XuGap.ActualU1AdjointAlgebraU01
open XuGap.ActualU2GaugeMass LatticeDag.Periodic
open scoped Matrix Matrix.Norms.L2Operator
namespace MagneticVacuum

open XuGap.ActualU2APShiftPower

variable {n : ℕ} [NeZero n]

theorem flat_move (a : Fin 3) (s : Fin 4) (x : Site n) (v : Slot n → ℂ) :
    ((Magnetic.shift (identityConfig n) (axis a)) *ᵥ v) (x,s,a) =
      spinSeam x (axis a) * v (advance x (axis a),s,a) := by
  simp [Matrix.mulVec, dotProduct, flat_row, ite_mul]

theorem power_move (hn : 1 < n) (a : Fin 3) (s : Fin 4) (x : Site n)
    (v : Slot n → ℂ) (k : ℕ) :
    ((Magnetic.shift (identityConfig n) (axis a)) ^ k *ᵥ v) (x,s,a) =
      apPhase x (axis a) k * v (((advancePerm (axis a)) ^ k) x,s,a) := by
  induction k generalizing v with
  | zero => simp [apPhase_zero]
  | succ k ih =>
    rw [pow_succ, ← Matrix.mulVec_mulVec, ih, flat_move, apPhase_step hn, mul_assoc]
    rw [pow_succ']
    rfl

theorem anti_cycle (hn : 1 < n) (a : Fin 3) (s : Fin 4) (x : Site n) (v : Slot n → ℂ) :
    ((Magnetic.shift (identityConfig n) (axis a)) ^ n *ᵥ v) (x,s,a) = -v (x,s,a) := by
  rw [power_move hn, apPhase_n, advancePow_n, neg_one_mul]
  rfl

end MagneticVacuum

#print axioms MagneticVacuum.flat_move
#print axioms MagneticVacuum.power_move
#print axioms MagneticVacuum.anti_cycle
