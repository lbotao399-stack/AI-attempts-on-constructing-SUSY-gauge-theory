import IndexFour.Section

noncomputable section
namespace IndexFour.Inter
open scoped Matrix Kronecker BigOperators Matrix.L2OpNorm
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01 XuGap.ActualU1GaugeAdmissionU01
open Matrix

abbrev E := Fin 2 × Fin 2
abbrev Both := E ⊕ E

/-- Complete one column by its quaternionic conjugate. -/
def quat (s : Pair) (k : Fin 2) : Pair := !![s 0 k, -star (s 1 k); s 1 k, star (s 0 k)]

def mass (s : Pair) (k : Fin 2) : ℂ := star (s 0 k) * s 0 k + star (s 1 k) * s 1 k

theorem mass_sum (s : Pair) : mass s 0 + mass s 1 = (sq s : ℂ) := by
  rw [sq_trace]
  simp [trace, Matrix.mul_apply, Fin.sum_univ_two, mass]

theorem quat_norm (s : Pair) (k : Fin 2) :
    (quat s k)ᴴ * quat s k = mass s k • (1 : Pair) ∧ quat s k * (quat s k)ᴴ = mass s k • (1 : Pair) := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [quat, mass, Matrix.one_apply, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

theorem quat_cov (u : SU2) (s : Pair) (k : Fin 2) : quat (fundamental u * s) k = fundamental u * quat s k := by
  rw [fundamental_form u]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [quat, Matrix.mul_apply, Fin.sum_univ_two]
  ring

theorem quat_sub (s t : Pair) (k : Fin 2) : quat (s - t) k = quat s k - quat t k := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [quat]
  ring

theorem kronH {A B C D : Type} (a : Matrix A B ℂ) (b : Matrix C D ℂ) :
    (a ⊗ₖ b)ᴴ = aᴴ ⊗ₖ bᴴ := by
  ext ⟨i,j⟩ ⟨k,l⟩
  simp [mul_comm]

/-- The two-by-two block matrix before making the colour identifications. -/
def core (s : Pair) : Matrix Both Both ℂ :=
  fromBlocks (quat s 0 ⊗ₖ (1 : Pair)) (-((1 : Pair) ⊗ₖ quat s 1))
    ((1 : Pair) ⊗ₖ (quat s 1)ᴴ) ((quat s 0)ᴴ ⊗ₖ (1 : Pair))

theorem core_sub (s t : Pair) : core (s - t) = core s - core t := by
  ext i j
  cases i <;> cases j <;>
    simp [core, quat_sub, kroneckerMap_apply, mul_sub, sub_mul]
  ring

theorem core_norm (s : Pair) : (core s)ᴴ * core s = (sq s : ℂ) • (1 : Matrix Both Both ℂ) := by
  rw [core, fromBlocks_conjTranspose, fromBlocks_multiply,
    ← fromBlocks_one (l := E) (m := E), fromBlocks_smul]
  simp only [conjTranspose_neg, kronH, conjTranspose_one, conjTranspose_conjTranspose,
    Matrix.neg_mul, Matrix.mul_neg, neg_neg, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul,
    (quat_norm s 0).1, (quat_norm s 1).2, (quat_norm s 1).1, (quat_norm s 0).2, smul_kronecker, kronecker_smul, one_kronecker_one,
    ← add_smul, add_comm (mass s 1), mass_sum, smul_zero, neg_add_cancel, add_neg_cancel]

def input (u : SU2) : Matrix Both Both ℂ :=
  fromBlocks ((1 : Pair) ⊗ₖ fundamental u) 0 0 (fundamental u ⊗ₖ (1 : Pair))

def output (u : SU2) : Matrix Both Both ℂ :=
  fromBlocks (fundamental u ⊗ₖ fundamental u) 0 0 1

theorem core_cov (u : SU2) (s : Pair) :
    output u * core s = core (fundamental u * s) * input u := by
  have h : (fundamental u)ᴴ * fundamental u = 1 := fund_unitaryL u
  simp only [output, core, input, quat_cov, fromBlocks_multiply, conjTranspose_mul,
    Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero, Matrix.mul_neg, Matrix.neg_mul,
    ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc, h, neg_zero]

end IndexFour.Inter
