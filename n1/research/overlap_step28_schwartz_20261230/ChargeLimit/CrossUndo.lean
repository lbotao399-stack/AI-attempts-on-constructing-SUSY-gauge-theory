import ChargeLimit.CenterSafe
import ChargeLimit.CenterWords

/-! Pull the two centered corrections back to the original exterior algebra.
Undoing a right multiplication reverses the sign of the half contraction. -/
noncomputable section
open Paper Matrix
open scoped Matrix.Norms.L2Operator
namespace ChargeLimit.Cross
variable {N : ℕ+} {X Y : Grassmann N} {b c d f ρ : ℝ}

open Finite (MatrixZ letters mixed)
variable {t β : ℝ} {κ : SU2 → ℝ} {U : GaugeField (N*2)} {k : ℕ}

open Center (undo convertRaw delta append removed extra ext slots)
variable {x : Lattice N} {Z : MatrixZ} {l : Fin k → Paper.Field} {y : Fin k → Lattice N}

lemma undo_deriv (p : Component N) (X : Grassmann N) :
    undo N (Paper.deriv p X) = Paper.deriv p (undo N X) :=
  (Contact.wick_deriv 1 p X).symm

lemma undo_delta (q : Component N) (X : Grassmann N) :
    undo N (delta q X) = delta q (undo N X) := by
  simp only [Center.delta_eq,map_sum,map_smul,undo_deriv]

theorem undo_append (i : Component N) (X : Grassmann N) :
    undo N (Center.append i X) = undo N X * gluino i := by
  have k := Center.insert (undo N X) i
  rw [Center.invert] at k
  rw [← k,Center.inverse]

theorem undo_right (i : Component N) (X : Grassmann N) :
    undo N (X * gluino i) = undo N X * gluino i - delta i (undo N X) := by
  apply eq_sub_iff_add_eq.mpr
  rw [← undo_delta,← map_add,← Center.append_eq,undo_append]

def reduction (p q : Component N) (X : Grassmann N) :=
  Paper.deriv p X * gluino q - (1/2:ℂ) • delta q (Paper.deriv p X)

theorem undo_removed (p q : Component N) (X : Grassmann N) :
    undo N (removed p q (convertRaw N X)) = reduction p q X := by
  rw [removed,map_add,undo_right,map_smul,undo_delta,undo_deriv,Center.inverse,reduction]
  have k (A B : Grassmann N) :
      (A-B)+(1/2:ℂ) • B = A - (1/2:ℂ) • B := by
    have hp : (1/2:ℂ) • B + (1/2:ℂ) • B = B := by
      rw [← add_smul,show (1/2:ℂ)+1/2 = 1 by norm_num,one_smul]
    exact eq_sub_iff_add_eq.mpr (by rw [add_assoc,hp,sub_add_cancel])
  exact k _ _

end ChargeLimit.Cross
