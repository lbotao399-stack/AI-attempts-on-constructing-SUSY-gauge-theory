import GaugeFieldConstruction.ComplexColors
import Mathlib.Tactic
/-!
# Constant invariant tensors on the adjoint

The adjoint of `SU(2)` is irreducible, so a matrix that commutes with it is a scalar.
--@upstream 5 11
lemma rt_ne : SU.rt ≠ 0 := fun h => by have := SU.rt_sq; rw [h] at this; norm_num at this

/-- The standard basis of the complexified Lie algebra. -/
def raise : sl := ⟨!![0,1;0,0], by rw [payable, Matrix.trace_fin_two]; simp⟩
def lower : sl := ⟨!![0,0;1,0], by rw [payable, Matrix.trace_fin_two]; simp⟩
def torus : sl := ⟨!![1,0;0,-1], by rw [payable, Matrix.trace_fin_two]; simp⟩
lemma rep_raise : repX raise.val = !![0,SU.rt,0;0,0,SU.rt;0,0,0] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [repX, SU.sheetD, raise]
lemma rep_lower : repX lower.val = !![0,0,0;SU.rt,0,0;0,SU.rt,0] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [repX, SU.sheetD, lower]
lemma rep_torus : repX torus.val = !![2,0,0;0,0,0;0,0,-2] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [repX, SU.sheetD, torus]

theorem pure_singular (W : U) : pure W ↔ ∃ a : ℂ, W = a • (1 : U) := by
  constructor; swap
  · rintro ⟨a,rfl⟩ i; simp
  intro p
  have h (b : sl) (i j : Sheet) := Matrix.ext_iff.mpr (earned_pure W p b) i j
  have t (i j) := h torus i j
  have r (i j) := h raise i j
  rw [rep_torus] at t; rw [rep_raise] at r
  have n := rt_ne
  have r01 := r 0 1; have r12 := r 1 2
  have t01 := t 0 1; have t02 := t 0 2; have t10 := t 1 0
  have t12 := t 1 2; have t20 := t 2 0; have t21 := t 2 1
  simp [Matrix.mul_apply, Fin.sum_univ_succ] at r01 r12 t01 t02 t10 t12 t20 t21
  refine ⟨W 0 0, ?_⟩
  have e1 : W 1 1 = W 0 0 := mul_right_cancel₀ n (by linear_combination -r01)
  have e2 : W 2 2 = W 1 1 := mul_right_cancel₀ n (by linear_combination -r12)
  ext i j; fin_cases i <;> fin_cases j <;> simp <;> first
    | exact e1
    | exact e2.trans e1
    | assumption
    | linear_combination (1/4 : ℂ)*t02
    | linear_combination (-1/4 : ℂ)*t02
    | linear_combination (1/4 : ℂ)*t20
    | linear_combination (-1/4 : ℂ)*t20
end YM.GaugeFieldConstruction.Matter
