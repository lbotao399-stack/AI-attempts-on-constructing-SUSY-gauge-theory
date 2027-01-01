import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-! Explicit symmetric-square to real i-Pauli intertwiner. Matrices are
in the literal old Real i-Pauli and author's symmetric tensor basis. -/
noncomputable section
open Matrix Complex
open scoped Matrix
namespace B7ActualOldAuthorColor

def rt : ℂ := (Real.sqrt 2 : ℂ)
def h : ℂ := rt / 2
def J : Matrix (Fin 2) (Fin 2) ℂ := !![0,1;-1,0]
def B : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![!![0,I;I,0], !![0,1;-1,0], !![I,0;0,-I]]
def sym : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![!![1,0;0,0], !![0,h;h,0], !![0,0;0,1]]
def C : Matrix (Fin 3) (Fin 3) ℂ :=
  !![-I*h,0,I*h; h,0,h; 0,I,0]
theorem rt_sq : rt*rt=2 := by
  unfold rt
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
  norm_num
theorem h_sq : h*h=1/2 := by
  unfold h
  calc
    (rt / 2) * (rt / 2) = (rt * rt) / 4 := by ring
    _ = _ := by rw [rt_sq]; norm_num
theorem h_real : star h=h := by
  unfold h rt
  simp
theorem h_pow : h^2=(1/2:ℂ) := by simpa [pow_two] using h_sq
theorem rt_pow : rt^2=2 := by simpa [pow_two] using rt_sq
theorem hs : (starRingEnd ℂ) h=h := h_real
theorem C_unitary_left : star C * C = 1 := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [C, Matrix.mul_apply, Fin.sum_univ_succ, hs, Complex.I_mul_I] <;>
    ring_nf <;> norm_num [Complex.I_sq,h_pow]
theorem C_unitary_right : C * star C = 1 := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [C, Matrix.mul_apply, Fin.sum_univ_succ, hs, Complex.I_mul_I] <;>
    ring_nf <;> norm_num [Complex.I_sq,h_pow]
theorem C_basis (j : Fin 3) :
    ∑ a : Fin 3, C a j • B a = rt • (sym j * J) := by
  fin_cases j <;> ext a b <;> fin_cases a <;> fin_cases b <;>
    simp [C,B,sym,J,h,Fin.sum_univ_succ,Complex.I_mul_I] <;>
    ring_nf <;> simp [Complex.I_sq,rt_pow] <;> ring
theorem J_invariant (A : Matrix (Fin 2) (Fin 2) ℂ) (hd : A.det=1) :
    A.transpose * J * A = J := by
  rw [Matrix.det_fin_two] at hd
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [J, Matrix.mul_apply, Fin.sum_univ_succ] <;>
    first | ring1 | linear_combination hd | linear_combination -hd
def each (A : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![A 0 0*A 0 0, rt*(A 0 0*A 0 1), A 0 1*A 0 1;
    rt*(A 0 0*A 1 0), A 0 0*A 1 1+A 0 1*A 1 0, rt*(A 0 1*A 1 1);
    A 1 0*A 1 0, rt*(A 1 0*A 1 1), A 1 1*A 1 1]
theorem each_basis (A : Matrix (Fin 2) (Fin 2) ℂ) (j : Fin 3) :
    ∑ a : Fin 3, each A a j • sym a = A * sym j * A.transpose := by
  fin_cases j <;> ext a b <;> fin_cases a <;> fin_cases b <;>
    simp [each,sym,h,Matrix.mul_apply,Fin.sum_univ_succ] <;>
    ring_nf <;> first | ring1 | linear_combination (A 0 0*A 1 0/2)*rt_sq | linear_combination (A 0 1*A 1 1/2)*rt_sq 
end B7ActualOldAuthorColor
