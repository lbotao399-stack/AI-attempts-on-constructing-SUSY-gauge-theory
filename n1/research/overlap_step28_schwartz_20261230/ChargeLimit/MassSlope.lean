import ChargeLimit.MassRatio

/-! Absorb the worst possible degree, two per insertion, into the
exponential lower bound. The fourth-root dependence on arity is
retained instead of replacing it with a smaller linear bound. -/
noncomputable section
open Paper Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace ChargeLimit.MassBound
variable {n : Type} [Fintype n] [DecidableEq n] {N : ℕ+}
open Minor Contact ChargeLimit.Finite MeasureTheory Filter
open scoped Topology SchwartzMap
variable {β : ℝ} {c : SU2 → ℝ} {U : GaugeField (N*2)} {k : ℕ}
open Pressure

def coefficient (k : ℕ) := Real.sqrt (Real.sqrt (Real.exp 1 * (3/(49*(k:ℝ)))))

lemma coefficient_pos (hk : 0 < k) : 0 < coefficient k := by unfold coefficient; positivity

lemma coefficient_pow (k : ℕ) :
    coefficient k ^ 4 = Real.exp 1 * (3/(49*(k:ℝ))) := by
  rw [coefficient,show ∀ x : ℝ, x^4 = (x^2)^2 from fun x => pow_mul _ 2 2,
    Real.sq_sqrt (Real.sqrt_nonneg _),Real.sq_sqrt (by positivity)]

lemma tangent (x : ℝ) : Real.exp 1 * x ≤ Real.exp x := by
  have h := Real.add_one_le_exp (x-1)
  rw [sub_add_cancel] at h
  exact (mul_le_mul_of_nonneg_left h (Real.exp_pos _).le).trans_eq
    (by rw [← Real.exp_add,add_sub_cancel])

theorem slope (N : ℕ+) (hk : 0 < k) {t : ℝ} (ht : 0 < t) :
    ∃ d : ℝ, 1 ≤ d ∧ coefficient k * (N:ℝ) ≤ d * t⁻¹ ∧
      (d^2)^k = Real.exp ((t^2)^2 * rate N) := by
  let u := ((t^2)^2 * rate N) / (2*(k:ℝ))
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  refine ⟨Real.exp u,Real.one_le_exp_iff.mpr (by unfold u rate; positivity),?_,?_⟩
  · rw [← div_eq_mul_inv,le_div_iff₀ ht]
    apply le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) (Real.exp_pos _).le
    rw [mul_pow,mul_pow,coefficient_pow,← Real.exp_nat_mul]
    refine le_trans (le_of_eq ?_) (tangent _)
    unfold u rate
    push_cast
    ring
  rw [← Real.exp_nat_mul,← Real.exp_nat_mul]
  congr 1
  unfold u
  push_cast
  field_simp

end ChargeLimit.MassBound
