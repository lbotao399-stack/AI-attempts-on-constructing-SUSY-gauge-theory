import IndexTransport.Transport

/-! Intertwining the sign series only requires the linear relation and convergence on both sides. -/

noncomputable section

open Filter Topology Set Function
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate ComplexOrder
open XuGap.ActualU1WilsonGapAlgebraU01 XuGap.ActualU1PolarityConvergenceU01
open XuGap.ActualU1MatrixSpectralU01
open XuGap.ActualFiniteSU2OverlapU01 (signCoeff)
open IndexTransport
namespace WilsonCompare

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    {H : Matrix I I ℂ} {K : Matrix J J ℂ} {U : Matrix J I ℂ}

omit [DecidableEq I] [DecidableEq J] in
theorem intertwine_sum (A : ℕ → Matrix J J ℂ) (B : ℕ → Matrix I I ℂ)
    (a : Summable A) (b : Summable B) (e : ∀ k, A k * U = U * B k) :
    (∑' k, A k) * U = U * (∑' k, B k) := by
  let r : Matrix J J ℂ →+ Matrix J I ℂ :=
    ⟨⟨fun C => C * U,Matrix.zero_mul _⟩,fun X Y => Matrix.add_mul _ _ _⟩
  let l : Matrix I I ℂ →+ Matrix J I ℂ :=
    ⟨⟨fun C => U * C,Matrix.mul_zero _⟩,fun X Y => Matrix.mul_add _ _ _⟩
  have x : Continuous r := continuous_id.matrix_mul continuous_const
  have y : Continuous l := continuous_const.matrix_mul continuous_id
  exact (a.hasSum.map r x).unique ((b.hasSum.map l y).congr_fun e)

theorem intertwine_rest (e : K * U = U * H) : rest K * U = U * rest H := by
  rw [rest,rest,Matrix.sub_mul,Matrix.mul_sub,Matrix.one_mul,Matrix.mul_one,
    Matrix.smul_mul,Matrix.mul_smul,pow_two,pow_two,Matrix.mul_assoc,e,
    ← Matrix.mul_assoc,e,Matrix.mul_assoc]

theorem intertwine_power (e : K * U = U * H) (k : ℕ) : K^k * U = U * H^k := by
  induction k with
  | zero => rw [pow_zero,pow_zero,Matrix.one_mul,Matrix.mul_one]
  | succ k ih =>
    rw [pow_succ,pow_succ,Matrix.mul_assoc,e,← Matrix.mul_assoc,ih,Matrix.mul_assoc]

variable [Nonempty I] [Nonempty J]

theorem summable_sign (h : Covered H) :
    Summable fun k : ℕ => (signCoeff k:ℂ) • (rest H)^k := by
  apply (summable_geometric_of_lt_one (norm_nonneg (rest H)) (h.residual.trans_lt
    (by norm_num : (1023/1024:ℝ) < 1))).of_norm_bounded
  intro k
  rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (signCoeff_nonneg k)]
  exact (mul_le_of_le_one_left (norm_nonneg _) (signCoeff_le_one k)).trans (norm_pow_le _ _)

theorem natural (a : Covered H) (b : Covered K) (e : K * U = U * H) :
    matrixSign K * U = U * matrixSign H := by
  have z := intertwine_sum (U:=U) _ _ (summable_sign b) (summable_sign a) fun k => by
    rw [Matrix.smul_mul,Matrix.mul_smul,intertwine_power (intertwine_rest e)]
  rw [matrixSign,matrixSign,Matrix.mul_assoc,z,← Matrix.mul_assoc,
    Matrix.smul_mul,e,← Matrix.mul_smul,Matrix.mul_assoc]

end WilsonCompare

#print axioms WilsonCompare.intertwine_sum
#print axioms WilsonCompare.intertwine_rest
#print axioms WilsonCompare.intertwine_power
#print axioms WilsonCompare.summable_sign
#print axioms WilsonCompare.natural
