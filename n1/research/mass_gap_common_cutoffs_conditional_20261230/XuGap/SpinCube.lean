import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Vacuum boost cost for the odd curl

Use three unrestricted spin indices, before symmetrizing. The rapidity
is log n. The inverse can be obtained by reversing the unit axis.
Complex conjugation leaves the squared cost unchanged.
-/
noncomputable section
open Real
open scoped ComplexConjugate
namespace XuGap

abbrev SpinTriple := Fin 2 × Fin 2 × Fin 2

def pauliAxis (u : Fin 3 → ℝ) (i j : Fin 2) : ℂ :=
  if i = j then (if i = 0 then (u 2 : ℂ) else -(u 2 : ℂ))
  else if i = 0 then ⟨u 0,-u 1⟩ else ⟨u 0,u 1⟩

def cubeSpinEntry (n : ℕ) (u : Fin 3 → ℝ) (i j : Fin 2) : ℂ :=
  let x := √(n:ℝ)
  ((if i = j then (x+x⁻¹)/2 else 0 : ℝ) : ℂ) +
    (((x-x⁻¹)/2 : ℝ) : ℂ) * pauliAxis u i j

def spinCubeEntry (n : ℕ) (u : Fin 3 → ℝ) (i j : SpinTriple) : ℂ :=
  cubeSpinEntry n u i.1 j.1 * cubeSpinEntry n u i.2.1 j.2.1 * cubeSpinEntry n u i.2.2 j.2.2

variable {u : Fin 3 → ℝ} {n : ℕ}

theorem pauliAxis_bound (hu : (u 0)^2+(u 1)^2+(u 2)^2 = 1) (i j : Fin 2) :
    ‖pauliAxis u i j‖ ≤ 1 := by
  apply le_of_sq_le_sq _ zero_le_one
  rw [Complex.sq_norm]
  fin_cases i <;> fin_cases j <;>
    simp [pauliAxis,Complex.normSq_apply] <;>
    nlinarith [sq_nonneg (u 0),sq_nonneg (u 1),sq_nonneg (u 2)]

theorem spinEntry_bound (hn : 0 < n) (hu : (u 0)^2+(u 1)^2+(u 2)^2 = 1) (i j : Fin 2) :
    ‖cubeSpinEntry n u i j‖ ≤ √(n:ℝ) := by
  let x := √(n:ℝ)
  have h : 1 ≤ x := by
    apply Real.one_le_sqrt.mpr
    exact_mod_cast hn
  have hi := inv_le_one_of_one_le₀ h
  have hs : 0 ≤ (x-x⁻¹)/2 := by linarith
  have hc : 0 ≤ (x+x⁻¹)/2 := by positivity
  have he : |(if i = j then (x+x⁻¹)/2 else 0 : ℝ)| ≤ (x+x⁻¹)/2 := by
    split
    · exact (abs_of_nonneg hc).le
    simpa using hc
  change ‖((if i = j then (x+x⁻¹)/2 else 0 : ℝ) : ℂ) +
    (((x-x⁻¹)/2 : ℝ) : ℂ) * pauliAxis u i j‖ ≤ x
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_real,Real.norm_of_nonneg hs]
  exact (add_le_add he (mul_le_of_le_one_right hs (pauliAxis_bound hu i j))).trans_eq (by ring)

theorem spinCubeEntry_bound (hn : 0 < n) (hu : (u 0)^2+(u 1)^2+(u 2)^2 = 1) (i j : SpinTriple) :
    ‖spinCubeEntry n u i j‖^2 ≤ (n:ℝ)^3 ∧ ‖conj (spinCubeEntry n u i j)‖^2 ≤ (n:ℝ)^3 := by
  have he (a b : Fin 2) : ‖cubeSpinEntry n u a b‖^2 ≤ (n:ℝ) :=
    (pow_le_pow_left₀ (norm_nonneg _) (spinEntry_bound hn hu a b) 2).trans_eq
      (Real.sq_sqrt (Nat.cast_nonneg _))
  rw [RCLike.norm_conj,and_self,spinCubeEntry,norm_mul,norm_mul,mul_pow,mul_pow,
    pow_succ (n:ℝ) 2,sq (n:ℝ)]
  exact mul_le_mul (mul_le_mul (he _ _) (he _ _) (sq_nonneg _) (by positivity))
    (he _ _) (sq_nonneg _) (by positivity)

#print axioms XuGap.pauliAxis_bound
#print axioms XuGap.spinEntry_bound
#print axioms XuGap.spinCubeEntry_bound
end XuGap
