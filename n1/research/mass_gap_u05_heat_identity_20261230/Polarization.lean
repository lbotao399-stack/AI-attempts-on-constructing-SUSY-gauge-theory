import ThermalWords.PairEquation

/-! Recover the two positions in a field from its sum using one logistic matrix. -/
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
variable {V K : A} {u : ℝ} {R : Op n}

def Logistic (H : Op n) (u : ℝ) (R : Op n) :=
  R * (transfer H u + 1) = transfer H u

def fullColumn (F : Fermions (Slot n) A) (K : A) (i : Slot n) := col F true i * K

omit [NeZero n] [CompleteSpace A] in
theorem recover_left (a b : Slot n → A) {E : Op n} (p : a = rows E b)
    (e : R * (E + 1) = E) : rows R (a+b) = a := by
  rw [p]
  have t := rows_mul R (E+1) b
  rw [e,rows_add,rows_one] at t
  exact t.symm

omit [NeZero n] [CompleteSpace A] in
theorem sum_col (K : A) :
    fullColumn F K = Complex.I •
      ((fun i => F.removal i * K) + fun i => partnerCreation F i * K) := by
  funext i
  rw [fullColumn,complete_col,smul_mul_assoc,add_mul]
  rfl

theorem returned (h : Filled F occupation) (e : Hᵀ * J = J * H)
    (v : BaseState F V) (p : Logistic H u R) :
    rows R (fullColumn F (seed F V H u)) =
      fun i => Complex.I • (F.removal i * seed F V H u) := by
  rw [sum_col,scale_rows,recover_left _ _ (evolved F h e v u) p]
  rfl

#print axioms ThermalWords.Logistic
#print axioms ThermalWords.fullColumn
#print axioms ThermalWords.recover_left
#print axioms ThermalWords.sum_col
#print axioms ThermalWords.returned

end ThermalWords
end
