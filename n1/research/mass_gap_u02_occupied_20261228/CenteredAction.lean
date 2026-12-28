import XuGap.ExteriorContact
import XuGap.EquationUnits

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure.Occupied

/-!
# The contact shear and the centered CAR

All operators act on bras in order. The complex bilinear
annihilation test becomes an adjoint after conjugating the row.
-/

variable {I : Type} [Fintype I]

def centered (C : Matrix I I ℂ) : Test I →ₗ[ℂ] Acting I :=
  raw + remove.comp C.vecMulLinear

theorem centered_apply (C : Matrix I I ℂ) (u : Test I) (a : Bra I) :
    centered C u a = raw u a + remove (u ᵥ* C) a := rfl

theorem centered_empty (C : Matrix I I ℂ) (u : Test I) :
    centered C u 1 = gen u := by
  rw [centered_apply,remove_empty,add_zero,raw_apply,one_mul]

theorem remove_centered (C : Matrix I I ℂ) (z u : Test I) (a : Bra I) :
    remove z (centered C u a) = (z ⬝ᵥ u) • a - centered C u (remove z a) := by
  rw [centered_apply,map_add,remove_raw,remove_anti,centered_apply]
  abel

theorem skew_tests {C : Matrix I I ℂ} (hc : Cᵀ = -C) (u v : Test I) :
    (u ᵥ* C) ⬝ᵥ v = -((v ᵥ* C) ⬝ᵥ u) := by
  rw [← Matrix.dotProduct_mulVec,← Matrix.vecMul_transpose,hc,Matrix.vecMul_neg,
    dotProduct_neg,dotProduct_comm]

theorem centered_anti {C : Matrix I I ℂ} (hc : Cᵀ = -C) (u v : Test I) (a : Bra I) :
    centered C u (centered C v a) = - centered C v (centered C u a) := by
  simp only [centered_apply,map_add,remove_raw]
  rw [remove_anti (u ᵥ* C),raw_anti v u,skew_tests hc u,neg_smul]
  abel

theorem centered_repeat {C : Matrix I I ℂ} (hc : Cᵀ = -C) (u : Test I) (a : Bra I) :
    centered C u (centered C u a) = 0 := by
  have h : (2:ℂ) • centered C u (centered C u a) = 0 := by
    rw [two_smul,← eq_neg_iff_add_eq_zero]
    exact centered_anti hc u u a
  exact (smul_eq_zero.mp h).resolve_left (by norm_num)

variable {n : ℕ}

theorem charge_transpose : (charge (n := n))ᵀ = -charge := by
  ext i j
  simp only [Matrix.transpose_apply,Matrix.neg_apply,charge,liftSpin]
  rw [skew_charge i.2.1 j.2.1]
  simp only [eq_comm (a := j.1),eq_comm (a := j.2.2)]
  split <;> simp

theorem charge_square : charge * charge (n := n) = -1 := by
  have e := charge_inverse (n := n)
  rw [neg_mul] at e
  exact neg_eq_iff_eq_neg.mp e

#print axioms XuGap.OriginalMeasure.Occupied.centered_apply
#print axioms XuGap.OriginalMeasure.Occupied.centered_empty
#print axioms XuGap.OriginalMeasure.Occupied.remove_centered
#print axioms XuGap.OriginalMeasure.Occupied.skew_tests
#print axioms XuGap.OriginalMeasure.Occupied.centered_anti
#print axioms XuGap.OriginalMeasure.Occupied.centered_repeat
#print axioms XuGap.OriginalMeasure.Occupied.charge_transpose
#print axioms XuGap.OriginalMeasure.Occupied.charge_square

end XuGap.OriginalMeasure.Occupied
