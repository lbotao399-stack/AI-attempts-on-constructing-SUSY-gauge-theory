import LiftTest

/-! One common spin entry detects the proposed quadratic matrix in all
seven cut choices. Indices start at zero. -/
set_option autoImplicit false
noncomputable section
open YM YM.Lattice YM.CF
open scoped Matrix
namespace Actual1655.EvenFlux

theorem cut_cliff_entry (l : Label) (hne : (blockL l).Nonempty) :
    ((∑ i ∈ blockL l, gammaOp i) * gammaOp (axisA l) * gammaOp (axisB l)) 0 2 ≠ 0 := by
  rcases l with ⟨(_|_),(_|_),(_|_),u⟩
  · simp [blockL,cutData] at hne
  all_goals
    simp only [blockL,axisA,axisB,cutData]
    simp [Finset.sum_insert,show (1:Axis) ≠ 2 by decide,
      show (1:Axis) ≠ 3 by decide,show (2:Axis) ≠ 3 by decide]
    simp only [Matrix.mul_apply,SpinIdx,Fin.sum_univ_succ,Matrix.add_apply,gammaOp,
      show (2:Fin 4) = Fin.succ (Fin.succ 0) from rfl,
      show (3:Fin 4) = Fin.succ (Fin.succ (Fin.succ 0)) from rfl,
      Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ,Matrix.of_apply]
    norm_num [Complex.I_mul_I,Complex.ext_iff]

theorem cut_entry_nonzero (N : Side) (l : Label) (hn : 2 ≤ N.val)
    (exc : exceptional l = true) :
    cutS2 N (blockL l) (axisA l) (axisB l) 0 2 ≠ 0 := by
  have hc := (cut_spec l exc).1
  have hne : (blockL l).Nonempty := Finset.card_pos.mp (by omega)
  have f : cutFactor N (blockL l) ≠ 0 :=
    right_ne_zero_of_mul (cutLambda_pos N (blockL l) hn hne).ne'
  rw [cutS2,cutG,← Finset.smul_sum,Matrix.smul_mul,Matrix.smul_mul,
    Matrix.smul_apply,Matrix.smul_apply]
  exact smul_ne_zero f (smul_ne_zero (cut_sin_pos N hn).ne' (cut_cliff_entry l hne))

#print axioms cut_cliff_entry
#print axioms cut_entry_nonzero
end Actual1655.EvenFlux
