import SeaDisk.OrthogonalSum
import SeaDisk.Chirality

/-! Separate the skew Wilson term into oriented spin hops on the original all-antiperiodic lattice. -/
noncomputable section
namespace SeaDisk
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
open XuGap.ActualFiniteSU2OverlapU01
open XuGap.ActualU1PolaritySpectralU01 XuGap.ActualU1AdmittedPolarityU01
open XuGap.ActualU1WilsonFrameU01 XuGap.ActualU1BlockShiftU01
open XuGap.ActualU2GWAlgebra XuGap.ActualU2SpinReality
open TwistedVacuum ThermalWords BoundaryWords
variable {n : ℕ} [NeZero n] {U : Config n} {β m t r : ℝ}
variable {μ ν : Fin 4} {i j : Slot n} {x y : Site n}

def stepSpin (U : Config n) (μ : Fin 4) := liftSpin (gammaSpin μ) * shift U μ

def direction (U : Config n) (μ : Fin 4) := stepSpin U μ - star (stepSpin U μ)

theorem spin_unitary (U : Config n) (μ : Fin 4) :
    star (stepSpin U μ) * stepSpin U μ = 1 := by
  rw [stepSpin,star_mul,← mul_assoc _ _ (shift U μ),mul_assoc _ _ (liftSpin _),
    liftSpin_star,gamma_star,liftSpin_mul,gamma_sq,liftSpin_one,mul_one,actual_shift_unitaryL]

theorem spin_support (h : stepSpin U μ i j ≠ 0) : j.1 = advance i.1 μ := by
  by_contra a
  apply h
  rw [stepSpin,liftSpin_block,shift_block,blockShift_mul]
  exact if_neg a

theorem skew_direction (U : Config n) (μ : Fin 4) :
    let A := wilsonLap U μ + liftSpin (gammaSpin μ) * wilsonDiff U μ
    A - star A = direction U μ := by
  dsimp only
  simp only [direction,stepSpin,wilsonLap,wilsonDiff,star_add,star_mul,
    star_smul,star_sub,star_one,star_star,liftSpin_star,gamma_star,
    show star (1/2:ℂ) = 1/2 by simp,← liftSpin_shift_star_commute,
    ← (liftSpin_shift_commute _ U μ).eq,smul_mul_assoc,mul_smul_comm,sub_mul,mul_sub]
  module

theorem skew_hops (U : Config n) :
    wilsonX U - star (wilsonX U) = ∑ μ, direction U μ := by
  rw [wilsonX,star_add,star_neg,star_one,star_sum,add_sub_add_left_eq_sub,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun μ _ => skew_direction U μ

#print axioms SeaDisk.stepSpin
#print axioms SeaDisk.direction
#print axioms SeaDisk.spin_unitary
#print axioms SeaDisk.spin_support
#print axioms SeaDisk.skew_direction
#print axioms SeaDisk.skew_hops

end SeaDisk
end
