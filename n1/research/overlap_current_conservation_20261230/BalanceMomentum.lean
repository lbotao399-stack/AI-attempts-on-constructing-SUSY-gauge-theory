import BalanceGenerator
import BalanceDerivative

/-!
# Field translations from differentiation, as in GoT.Proof.FieldTranslation
-/
noncomputable section
open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix
open GoT GoT.Theory LocalStress
namespace CurrentBalance
variable {T : Theory}

theorem momentum (s : Seed T) (h : Data T) (ν V) (f : Test) :
    T.U.P ν * T.field V f - T.field V f * T.U.P ν =
      (if ν = 0 then -1 else I : ℂ) • T.field (T.der ν V) f := by
  have k := reduced_gen h (EuclideanSpace.single ν 1) V f
  rw [base_dt s, PoincareRep.P, smul_mul_assoc, mul_smul_comm, smul_smul]
  refine (smul_sub _ _ _).symm.trans ?_
  rw [k, smul_neg, ← neg_smul]
  congr 1
  split_ifs <;> simp

#print axioms CurrentBalance.momentum
end CurrentBalance
