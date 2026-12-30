import EbDInverse
import EbDExp

/-! Express the error as a bounded multiplier acting on the second energy power. -/
noncomputable section
open Filter Topology Set
open scoped SchwartzMap ComplexConjugate
open GoT GoT.Theory FieldReconstruction InsertionEstimate ChiralValues GoT.CalculusLaws
namespace WordShift
variable {T : Theory}

def err (h : ℝ) (p : E4) : ℂ :=
  invSymbol p ^ 2 + (h : ℂ)⁻¹ *
    (invSymbol p ^ 2 + (-1) * (heat h p * invSymbol p ^ 2)) + (-1) * invSymbol p

theorem err_bdd {h : ℝ} (t : 0 ≤ h) : BddSymbol (err h) :=
  add_bdd (add_bdd (pow_bdd 2) (mul_bdd (const_bdd _) (add_bdd (pow_bdd 2)
    (mul_bdd (const_bdd _) (mul_bdd (heat_bdd t) (pow_bdd 2)))))) (mul_bdd (const_bdd _) inv_bdd)

theorem err_formula {h : ℝ} (t : 0 < h) {p : E4} (k : p ∈ forwardCone) :
    err h p = (((-(Real.exp (-h * p 0) + (-1) + h * p 0)) / (h * (1+p 0)^2) : ℝ) : ℂ) := by
  rw [err,inv_formula k,heat,max_eq_left k.1]
  have e : (1 : ℂ) + p 0 ≠ 0 := by
    have j : (0 : ℝ) < 1 + p 0 := by linarith [k.1]
    rw [← Complex.ofReal_one,← Complex.ofReal_add,ne_eq,Complex.ofReal_eq_zero]
    exact j.ne'
  have d : (h : ℂ) ≠ 0 := by exact_mod_cast t.ne'
  push_cast
  field_simp
  ring

theorem err_le {h : ℝ} (t : 0 < h) {p : E4} (k : p ∈ forwardCone) : ‖err h p‖ ≤ h := by
  rw [err_formula t k,Complex.norm_real,Real.norm_eq_abs,neg_div,abs_neg,← sub_eq_add_neg]
  exact residual t k.1

theorem err_read (B : T.U.BorelCalculus) {h : ℝ} (t : 0 < h) (v : T.U.smooth) :
    B.read (err h) (T.U.energy 2 v) =
      (v : T.H) + (h : ℂ)⁻¹ • ((v : T.H) - B.read (heat h) v) - (T.U.energy 1 v : T.H) := by
  have z := mul_bdd (heat_bdd t.le) (pow_bdd 2)
  have y := mul_bdd (const_bdd (-1)) z
  have x := add_bdd (pow_bdd 2) y
  have a := mul_bdd (const_bdd (h : ℂ)⁻¹) x
  have b := mul_bdd (const_bdd (-1)) inv_bdd
  have j : B.read invSymbol (T.U.energy 2 v) = (T.U.energy 1 v : T.H) := by
    rw [show (2 : ℕ) = 1+1 from rfl,sum_energy T 1 1,cancel]
  unfold err
  rw [B.add _ _ (add_bdd (pow_bdd 2) a) b,B.add _ _ (pow_bdd 2) a,B.smul _ _ x,
    B.add _ _ (pow_bdd 2) y,B.smul _ _ z,B.mul _ _ (heat_bdd t.le) (pow_bdd 2),
    B.smul _ _ inv_bdd]
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.neg_apply,ContinuousLinearMap.mul_apply,cancel_pow,j,neg_one_smul,sub_eq_add_neg]

#print axioms WordShift.err
#print axioms WordShift.err_bdd
#print axioms WordShift.err_formula
#print axioms WordShift.err_le
#print axioms WordShift.err_read
end WordShift
