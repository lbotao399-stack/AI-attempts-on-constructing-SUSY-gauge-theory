import EbDInverse

/-! One forward difference gains a factor t against a single energy power. -/
noncomputable section
open Filter Topology Set
open scoped SchwartzMap ComplexConjugate NNReal
open GoT GoT.Theory FieldReconstruction InsertionEstimate ChiralValues GoT.CalculusLaws WordShift
namespace SlabTransfer
variable {T : Theory}

theorem drop_symbol {t : ℝ} (h : 0 < t) {p : E4} (k : p ∈ forwardCone) :
    ‖invSymbol p + (-1) * (heat t p * invSymbol p)‖ ≤ t := by
  rw [neg_one_mul,← sub_eq_add_neg,← one_sub_mul,inv_formula k,heat,max_eq_left k.1,
    norm_mul,norm_inv,← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,
    Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs]
  have a : Real.exp (-t * p 0) ≤ 1 := Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr h.le) k.1)
  have u : 0 < 1 + p 0 := by linarith [k.1]
  rw [abs_of_nonneg (sub_nonneg.mpr a),abs_of_pos u,← div_eq_mul_inv]
  apply (div_le_iff₀ u).mpr
  linarith [Real.add_one_le_exp (-t * p 0)]

theorem drop_heat (B : T.U.BorelCalculus) {t : ℝ} (h : 0 < t) (v : T.U.smooth) :
    ‖(v : T.H) - B.read (heat t) v‖ ≤ t * ‖(T.U.energy 1 v : T.H)‖ := by
  have b := mul_bdd (heat_bdd h.le) inv_bdd
  have a := mul_bdd (const_bdd (-1)) b
  have d := cone_bound B (add_bdd inv_bdd a) h.le (fun _ k => drop_symbol h k)
  have e := (ContinuousLinearMap.le_opNorm _ (T.U.energy 1 v : T.H)).trans
    (mul_le_mul_of_nonneg_right d (norm_nonneg _))
  rw [B.add _ _ inv_bdd a,B.smul _ _ b,B.mul _ _ (heat_bdd h.le) inv_bdd,
    ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,ContinuousLinearMap.mul_apply,
    WordShift.cancel,neg_one_smul,← sub_eq_add_neg] at e
  exact e

#print axioms SlabTransfer.drop_symbol
#print axioms SlabTransfer.drop_heat
end SlabTransfer
