import TwistedVacuum.Unpacking

/-! Direct contraction with the supplied spin matrices, in physical order and with no row conjugation. -/
noncomputable section
namespace TwistedVacuum
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology
open scoped Matrix Matrix.L2OpNorm
open XuGap.ActualFiniteSU2OverlapU01
variable {n : ℕ}

def spinForm {A : Type} [NormedRing A] [NormedAlgebra ℂ A]
    (M : Matrix (Fin 4) (Fin 4) ℂ) (v : Fin 4 → A) : A :=
  ∑ i, ∑ j, M i j • (v i * v j)

def centeredX (i : Seat n) : Fin 4 → Carrier (Slot n) :=
  ![act true (seat 1 i), -act true (seat 0 i), act false (seat 2 i), act false (seat 3 i)]

def allCreators (i : Seat n) (b : Fin 4) := act true (seat b i)

theorem charge_entries :
    chargeSpin = !![(0:ℂ),-1,0,0;1,0,0,0;0,0,0,1;0,0,-1,0] := by
  ext b c
  fin_cases b <;> fin_cases c <;>
    norm_num [chargeSpin,spinJ,gradingSpin,Matrix.mul_apply,Fin.sum_univ_four] <;>
    simp only [show (2:Fin 4)=Fin.succ (Fin.succ 0) from rfl,
      show (3:Fin 4)=Fin.succ (Fin.succ (Fin.succ 0)) from rfl,
      Matrix.cons_val_succ,Matrix.cons_val_zero] <;> norm_num

theorem spin_initial {A : Type} [NormedRing A] [NormedAlgebra ℂ A] (v : Fin 4 → A) :
    spinForm spinJ v = v 0 * v 1 - v 1 * v 0 + (v 2 * v 3 - v 3 * v 2) := by
  simp [spinForm,spinJ,Fin.sum_univ_four,sub_eq_add_neg,add_assoc]

theorem spin_charge {A : Type} [NormedRing A] [NormedAlgebra ℂ A] (v : Fin 4 → A) :
    spinForm chargeSpin v = -(v 0 * v 1) + v 1 * v 0 + (v 2 * v 3 - v 3 * v 2) := by
  rw [charge_entries]
  simp [spinForm,Fin.sum_univ_four,sub_eq_add_neg,add_assoc]

theorem initial_contraction (i : Seat n) :
    (1/2 : ℂ) • spinForm spinJ (allCreators i) = pairPlus i + pairMinus i := by
  rw [spin_initial]
  unfold allCreators pairPlus pairMinus twoActs
  rw [anti true true (seat 1 i) (seat 0 i) (.inl rfl),
    anti true true (seat 3 i) (seat 2 i) (.inl rfl),sub_neg_eq_add,sub_neg_eq_add]
  module

theorem mass_contraction (i : Seat n) :
    (-(1/2) : ℂ) • spinForm chargeSpin (centeredX i) =
      massPair (bitFermions occupation) i.1 i.2 := by
  rw [spin_charge]
  change (-(1/2) : ℂ) •
    (-(act true (seat 1 i) * -act true (seat 0 i)) +
      -act true (seat 0 i) * act true (seat 1 i) +
       (act false (seat 2 i) * act false (seat 3 i) -
         act false (seat 3 i) * act false (seat 2 i))) =
    act true (seat 0 i) * act true (seat 1 i) - act false (seat 2 i) * act false (seat 3 i)
  rw [mul_neg,neg_neg,neg_mul,anti true true (seat 1 i) (seat 0 i) (.inl rfl),
    anti false false (seat 3 i) (seat 2 i) (.inl rfl)]
  module

#print axioms TwistedVacuum.spinForm
#print axioms TwistedVacuum.centeredX
#print axioms TwistedVacuum.allCreators
#print axioms TwistedVacuum.charge_entries
#print axioms TwistedVacuum.spin_initial
#print axioms TwistedVacuum.spin_charge
#print axioms TwistedVacuum.initial_contraction
#print axioms TwistedVacuum.mass_contraction

end TwistedVacuum
end
