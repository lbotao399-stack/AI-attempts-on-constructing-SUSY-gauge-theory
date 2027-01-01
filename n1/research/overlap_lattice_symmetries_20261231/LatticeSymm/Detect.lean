import LatticeSymm.Observe

/-! Each spin component detects both coefficients already in the classical
free quotient. No assumption about the normalization of an interacting field. -/

noncomputable section

open scoped BigOperators
open LatticeGap XuGap.ActualFiniteSU2OverlapU01 LatticeDag LatticeDag.Symmetry
open LatticeDag.OneMap Recon.Quarter

open GoT GoT.Theory LatticeDag.FieldNodes
open scoped Matrix

namespace LatticeSymm


theorem gamma_square (a : Fin 4) : gammaSpin a * gammaSpin a = 1 := by
  have e : ∀ a i j : Fin 4, ∑ k, gTable a i k * gTable a k j = if i = j then 1 else 0 := by decide
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [gamma_table]
  simpa only [map_sum, map_mul, apply_ite GaussianInt.toComplex, map_one, map_zero] using
    congrArg GaussianInt.toComplex (e a i j)

theorem gamma_swap {a b : Fin 4} (h : a ≠ b) :
    gammaSpin b * gammaSpin a = -(gammaSpin a * gammaSpin b) := by
  have e : ∀ a b : Fin 4, a ≠ b → ∀ i j, ∑ k, gTable b i k * gTable a k j =
      -∑ k, gTable a i k * gTable b k j := by decide
  ext i j
  simp only [Matrix.mul_apply, Matrix.neg_apply, gamma_table]
  simpa only [map_sum, map_mul, map_neg] using congrArg GaussianInt.toComplex (e a b h i j)

theorem act_basis_ne {A B : Matrix (Fin 4) (Fin 4) ℂ} (h : A * B = 1) (i : Fin 4) :
    act A basis i ≠ 0 := by
  intro hz
  unfold act basis at hz
  simp only [← map_smul, ← map_sum, ExteriorAlgebra.ι_eq_zero_iff] at hz
  have row (j : Fin 4) : A i j = 0 := by
    simpa [Finset.sum_apply, Pi.single_apply] using congrFun hz j
  have diag := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℂ => M i i) h
  simp [Matrix.mul_apply, row] at diag

theorem three_ne (a b ν i : Fin 4) :
    act (gammaSpin a * gammaSpin b * gammaSpin ν) basis i ≠ 0 := by
  apply act_basis_ne (B := gammaSpin ν * (gammaSpin b * gammaSpin a))
  rw [← mul_assoc, mul_assoc _ (gammaSpin ν) (gammaSpin ν), gamma_square, mul_one,
    ← mul_assoc, mul_assoc _ (gammaSpin b) (gammaSpin b), gamma_square, mul_one, gamma_square]

theorem S_nonzero {a b : Fin 4} (h : a ≠ b) (ν i : Fin 4) :
    observe a b (currentS ν i) ≠ 0 := by
  rw [observed_S, gamma_swap h, neg_mul]
  have hn (M : Matrix (Fin 4) (Fin 4) ℂ) : act (-M) basis i = - act M basis i := by
    simp [act, Finset.sum_neg_distrib]
  rw [hn, sub_neg_eq_add, ← two_smul ℂ]
  exact smul_ne_zero (by norm_num) (three_ne a b ν i)

end LatticeSymm

#print axioms LatticeSymm.gamma_square
#print axioms LatticeSymm.gamma_swap
#print axioms LatticeSymm.act_basis_ne
#print axioms LatticeSymm.three_ne
#print axioms LatticeSymm.S_nonzero
