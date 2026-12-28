import XuGap.FilledLine

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure.Occupied

/-!
# Recovering the raw equations from any occupied ket

First resolve annihilation in the occupied subspace, then recover
creation from the same uncentered column. No division is involved.
-/

variable {n : ℕ} {P : Op n} {V : Ket (Slot n)}

theorem Quaternionic.forward {P : Op n} (p : Quaternionic P) :
    P * Jslot n = Jslot n * Pᵀ := by
  have t := congrArg (fun M => Jslot n * M * Jslot n) p.transposed
  simp only [← mul_assoc] at t
  rw [mul_assoc _ (Jslot n) (Jslot n),Jslot_sq,mul_neg,mul_one,neg_mul,
    one_mul,neg_mul,neg_inj] at t
  exact t.symm

theorem Filled.destruction (h : Filled P V) (p : Quaternionic P) (f : Test (Slot n)) :
    destroy n f V = originalColumn n (f ᵥ* P) V := by
  have t := h.empty f
  rw [Matrix.vecMul_sub,Matrix.vecMul_one,map_sub,LinearMap.sub_apply,sub_eq_zero] at t
  rw [column_particles,LinearMap.add_apply,Matrix.vecMul_vecMul,p.forward,
    ← Matrix.vecMul_vecMul,h.full,add_zero,t]

theorem Filled.creation (h : Filled P V) (p : Quaternionic P) (f : Test (Slot n)) :
    create n f V = originalColumn n (f ᵥ* Jslot n ᵥ* P) V -
      originalColumn n (f ᵥ* Jslot n) V := by
  rw [← h.destruction p,column_particles,LinearMap.add_apply,Matrix.vecMul_vecMul,
    Jslot_sq,Matrix.vecMul_neg,Matrix.vecMul_one,map_neg,LinearMap.neg_apply]
  abel

theorem Filled.contraction (h : Filled P V) (p : Quaternionic P) (f : Test (Slot n)) :
    slotY n f V = originalColumn n (f ᵥ* (Jslot n * (P - negChir n))) V := by
  rw [y_particles,LinearMap.add_apply,h.creation p,h.destruction p]
  have t : f ᵥ* negChir n ᵥ* Jslot n + f ᵥ* posJ n = f ᵥ* Jslot n := by
    rw [posJ,Matrix.vecMul_vecMul,← Matrix.vecMul_add,← add_mul,negChir,
      sub_add_cancel,one_mul]
  rw [mul_sub,← neg_J,Matrix.vecMul_sub,map_sub,LinearMap.sub_apply,
    ← Matrix.vecMul_vecMul,← t,Matrix.add_vecMul,map_add,LinearMap.add_apply,
    ← Matrix.vecMul_vecMul f (negChir n)]
  abel

#print axioms XuGap.OriginalMeasure.Occupied.Quaternionic.forward
#print axioms XuGap.OriginalMeasure.Occupied.Filled.destruction
#print axioms XuGap.OriginalMeasure.Occupied.Filled.creation
#print axioms XuGap.OriginalMeasure.Occupied.Filled.contraction

end XuGap.OriginalMeasure.Occupied
