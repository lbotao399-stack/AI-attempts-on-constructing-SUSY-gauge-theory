import XuGap.MagneticSpin947
import XuGap.ActualFiniteSU2OverlapU01

/-!
# Reflected positive-flux frame in the physical spin convention

The third coordinate changes sign on the auxiliary torus. The four
charged ground sections then occupy the literal plus block of the
regulator. The map also intertwines the anti-linear spin operations.
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 600000
set_option maxRecDepth 4000

open Matrix
open XuGap.MagneticSpin947
open XuGap.ActualFiniteSU2OverlapU01 (gradingSpin gammaSpin chargeSpin)

def toPhysical (v : Spin) : Fin 4 → ℂ :=
  ![-Complex.I * v 0, Complex.I * v 3, -v 1, v 2]

def toLandau (v : Fin 4 → ℂ) : Spin :=
  !₂[Complex.I * v 0, -v 2, v 3, -Complex.I * v 1]

theorem inverse_left (v : Spin) : toLandau (toPhysical v) = v := by
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [toLandau, toPhysical, Complex.I_mul_I, ←mul_assoc]

theorem inverse_right (v : Fin 4 → ℂ) : toPhysical (toLandau v) = v := by
  funext i
  fin_cases i <;> simp [toLandau, toPhysical, Complex.I_mul_I, ←mul_assoc]

theorem spin_unitary (v w : Spin) :
    (∑ i, star (toPhysical v i) * toPhysical w i) = ⟪v,w⟫_ℂ := by
  simp [PiLp.inner_apply, RCLike.inner_apply', Fin.sum_univ_four, toPhysical,
    Complex.I_mul_I]
  ring_nf
  simp [Complex.I_sq]


def act (i : Fin 4) (w : Fin 4 → ℂ) : Fin 4 → ℂ :=
  ![![-Complex.I*w 3, -Complex.I*w 2, Complex.I*w 1, Complex.I*w 0],
    ![-w 3, w 2, w 1, -w 0],
    ![-Complex.I*w 2, Complex.I*w 3, Complex.I*w 0, -Complex.I*w 1],
    ![w 2,w 3,w 0,w 1]] i

private theorem split4 {p : Fin 4 → Prop} (i : Fin 4)
    (a : p 0) (b : p 1) (c : p 2) (d : p 3) : p i := by
  fin_cases i
  · exact a
  · exact b
  · exact c
  · exact d

private theorem empty_row {n : ℕ} (M : Matrix (Fin 0) (Fin n) ℂ) (w : Fin n → ℂ) :
    M.mulVec w = ![] := by
  funext k
  exact Fin.elim0 k

theorem act_physical (i : Fin 4) (w : Fin 4 → ℂ) :
    (gammaSpin i).mulVec w = act i w := by
  induction i using split4 <;>
    simp only [gammaSpin, act, Function.comp_apply, empty_row, Matrix.cons_mulVec, Matrix.cons_dotProduct, Matrix.dotProduct_empty,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.vecHead, Matrix.vecTail, Matrix.cons_val_succ,
      zero_mul, add_zero, zero_add, one_mul, neg_mul]
  all_goals rfl

theorem relate0 (v : Spin) :
    act 0 (toPhysical v) = toPhysical (g1 v) := by
  funext k
  fin_cases k <;> simp [act, g1, toPhysical, Complex.I_mul_I, ←mul_assoc]


theorem relate1 (v : Spin) :
    act 1 (toPhysical v) = toPhysical (g2 v) := by
  funext k
  fin_cases k <;> simp [act, g2, toPhysical, Complex.I_mul_I, ←mul_assoc]


theorem relate2 (v : Spin) :
    act 2 (toPhysical v) = -toPhysical (g3 v) := by
  funext k
  fin_cases k <;> simp [act, g3, toPhysical, Complex.I_mul_I, ←mul_assoc]


theorem relate3 (v : Spin) :
    act 3 (toPhysical v) = toPhysical (g4 v) := by
  funext k
  fin_cases k <;> simp [act, g4, toPhysical, Complex.I_mul_I, ←mul_assoc]

theorem reflected_gamma (i : Fin 4) (v : Spin) :
    (gammaSpin i).mulVec (toPhysical v) =
      (if i = 2 then -toPhysical (gamma i v) else toPhysical (gamma i v)) := by
  refine (act_physical i (toPhysical v)).trans ?_
  induction i using split4
  · rw [if_neg (by decide)]
    exact relate0 v
  · rw [if_neg (by decide)]
    exact relate1 v
  · rw [if_pos rfl]
    exact relate2 v
  · rw [if_neg (by decide)]
    exact relate3 v

theorem grading_rule (w : Fin 4 → ℂ) :
    gradingSpin.mulVec w = ![w 0,w 1,-w 2,-w 3] := by
  simp only [gradingSpin, Function.comp_apply, empty_row, Matrix.cons_mulVec, Matrix.cons_dotProduct, Matrix.dotProduct_empty,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.vecHead, Matrix.vecTail, Matrix.cons_val_succ,
      zero_mul, add_zero, zero_add, one_mul, neg_mul]
  all_goals rfl

theorem pair_rule (w : Fin 4 → ℂ) :
    XuGap.ActualFiniteSU2OverlapU01.spinJ.mulVec w = ![w 1,-w 0,w 3,-w 2] := by
  simp only [XuGap.ActualFiniteSU2OverlapU01.spinJ, Function.comp_apply, empty_row, Matrix.cons_mulVec, Matrix.cons_dotProduct, Matrix.dotProduct_empty,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.vecHead, Matrix.vecTail, Matrix.cons_val_succ,
      zero_mul, add_zero, zero_add, one_mul, neg_mul]
  all_goals rfl


theorem physical_grading (v : Spin) :
    gradingSpin.mulVec (toPhysical v) = -toPhysical (chirality v) := by
  rw [grading_rule]
  funext i
  fin_cases i <;> simp [chirality, g1, g2, g3, g4, toPhysical, Complex.I_mul_I, ←mul_assoc]

theorem physical_pair (v : Spin) :
    XuGap.ActualFiniteSU2OverlapU01.spinJ.mulVec (fun i => star (toPhysical v i)) =
      toPhysical (spinJ v) := by
  rw [pair_rule]
  funext i
  fin_cases i <;> simp [spinJ, toPhysical]

theorem physical_charge (v : Spin) :
    chargeSpin.mulVec (fun i => star (toPhysical v i)) =
      toPhysical (spinJ (chirality v)) := by
  rw [chargeSpin, ←mulVec_mulVec, neg_mulVec, grading_rule, pair_rule]
  funext i
  fin_cases i <;> simp [chirality, spinJ, g1, g2, g3, g4, toPhysical, Complex.I_mul_I, ←mul_assoc]

theorem preferred_plus (z w : ℂ) :
    gradingSpin.mulVec (toPhysical !₂[z,0,0,w]) = toPhysical !₂[z,0,0,w] := by
  rw [grading_rule]
  funext i
  fin_cases i <;> simp [toPhysical]

theorem opposite_minus (z w : ℂ) :
    gradingSpin.mulVec (toPhysical !₂[0,z,w,0]) = -toPhysical !₂[0,z,w,0] := by
  rw [grading_rule]
  funext i
  fin_cases i <;> simp [toPhysical]

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.inverse_left
#print axioms XuGap.MagneticGrid.inverse_right
#print axioms XuGap.MagneticGrid.spin_unitary
#print axioms XuGap.MagneticGrid.act_physical
#print axioms XuGap.MagneticGrid.relate0
#print axioms XuGap.MagneticGrid.relate1
#print axioms XuGap.MagneticGrid.relate2
#print axioms XuGap.MagneticGrid.relate3
#print axioms XuGap.MagneticGrid.reflected_gamma
#print axioms XuGap.MagneticGrid.grading_rule
#print axioms XuGap.MagneticGrid.pair_rule
#print axioms XuGap.MagneticGrid.physical_grading
#print axioms XuGap.MagneticGrid.physical_pair
#print axioms XuGap.MagneticGrid.physical_charge
#print axioms XuGap.MagneticGrid.preferred_plus
#print axioms XuGap.MagneticGrid.opposite_minus
#print axioms XuGap.MagneticGrid.split4
#print axioms XuGap.MagneticGrid.empty_row
