import ThermalWords.Quartet

/-! An exact paired Gaussian equation on the whole CAR space for the evolved input. -/
noncomputable section
namespace ThermalWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function
open XuGap.ActualFiniteSU2OverlapU01
open TwistedVacuum PairedWords
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
variable {n : ℕ} {A : Type} [NormedRing A] [NormedAlgebra ℂ A]
variable (F : Fermions (Slot n) A)
open XuGap.ActualU2SpinReality
variable {H : Op n}
variable [NeZero n] [CompleteSpace A]
variable {V : A}

def seed (F : Fermions (Slot n) A) (V : A) (H : Op n) (u : ℝ) : A :=
  flow (quantize F H) u * (exponential (initial F) * V)

def transfer (H : Op n) (u : ℝ) := flow H u * flow H u

omit [NeZero n] in
theorem push_a (h : Filled F occupation) (u : ℝ) :
    (fun i => F.removal i * seed F V H u) =
      (fun i => flow (quantize F H) u * rows (flow H u) (fun j => F.removal j *
        (exponential (initial F) * V)) i) := by
  funext i
  rw [rows_suffix,seed,← mul_assoc,move_remove F h,mul_assoc]

theorem push_b (h : Filled F occupation) (e : Hᵀ * J = J * H) (u : ℝ) :
    (fun i => partnerCreation F i * seed F V H u) =
      (fun i => flow (quantize F H) u * rows (flow (-H) u) (fun j => partnerCreation F j *
        (exponential (initial F) * V)) i) := by
  funext i
  rw [rows_suffix,seed,← mul_assoc,move_partner F h e,mul_assoc]

omit [NeZero n] in
theorem flow_right (H : Op n) (u : ℝ) : flow H u * flow (-H) u = 1 := by
  simpa only [neg_neg] using flow_inv (-H) u

theorem evolved (h : Filled F occupation) (e : Hᵀ * J = J * H) (v : BaseState F V) (u : ℝ) :
    (fun i => F.removal i * seed F V H u) =
      rows (transfer H u) (fun i => partnerCreation F i * seed F V H u) := by
  rw [push_a F h,push_b F h e,rows_prefix,← rows_mul,transfer,Matrix.mul_assoc,flow_right,
    Matrix.mul_one,funext (starting F h v)]

#print axioms ThermalWords.seed
#print axioms ThermalWords.transfer
#print axioms ThermalWords.push_a
#print axioms ThermalWords.push_b
#print axioms ThermalWords.flow_right
#print axioms ThermalWords.evolved

end ThermalWords
end
