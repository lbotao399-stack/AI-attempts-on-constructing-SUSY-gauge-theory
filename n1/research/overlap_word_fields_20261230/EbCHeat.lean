import EbCClaim
import EbYShift
import FdHeatPhase

/-! The norm of a heat-damped difference quotient is controlled by the
damping width uniformly in the separate difference step. -/
noncomputable section
open Filter Topology Set
open scoped SchwartzMap ComplexConjugate NNReal InnerProductSpace
open GoT GoT.Theory FieldReconstruction InsertionEstimate ChiralValues WordEstimate OsReflection
open WordShift SlabTransfer GoT.CalculusLaws
namespace SlabCoefficients
variable {T : Theory} {I : Type}

theorem symbol_bound {s h : ℝ} (u : 0 < s) (d : 0 < h) {p : E4} (k : p ∈ forwardCone) :
    ‖(h : ℂ)⁻¹ * (heat s p * (1 + (-1) * heat h p))‖ ≤ s⁻¹ := by
  have e : ‖1 + (-1) * heat h p‖ ≤ h * p 0 := by
    rw [neg_one_mul,← sub_eq_add_neg,heat,max_eq_left k.1,← Complex.ofReal_one,
      ← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    have a : Real.exp (-h * p 0) ≤ 1 := Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr d.le) k.1)
    rw [abs_of_nonneg (sub_nonneg.mpr a)]
    linarith [Real.add_one_le_exp (-h * p 0)]
  rw [norm_mul,norm_inv,Complex.norm_real,Real.norm_of_nonneg d.le,norm_mul]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left e (norm_nonneg _))
    (by positivity : 0 ≤ h⁻¹)).trans ?_
  rw [mul_left_comm ‖heat s p‖,inv_mul_cancel_left₀ d.ne',mul_comm ‖heat s p‖]
  exact damped u k

theorem heat_difference (B : T.U.BorelCalculus) {s h : ℝ} (u : 0 < s) (d : 0 < h) (v : T.H) :
    ‖(h : ℂ)⁻¹ • B.read (heat s) (v - B.read (heat h) v)‖ ≤ s⁻¹ * ‖v‖ := by
  have z := mul_bdd (const_bdd (-1)) (heat_bdd d.le)
  have y := add_bdd (const_bdd 1) z
  have x := mul_bdd (heat_bdd u.le) y
  have a := mul_bdd (const_bdd (h : ℂ)⁻¹) x
  have f := cone_bound B a (by positivity : 0 ≤ s⁻¹) (fun _ k => symbol_bound u d k)
  have q := (ContinuousLinearMap.le_opNorm _ v).trans (mul_le_mul_of_nonneg_right f (norm_nonneg _))
  rw [B.smul _ _ x,B.mul _ _ (heat_bdd u.le) y,B.add _ _ (const_bdd _) z,
    B.smul _ _ (heat_bdd d.le),B.one,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.mul_apply,ContinuousLinearMap.add_apply,ContinuousLinearMap.one_apply,
    ContinuousLinearMap.smul_apply,neg_one_smul,← sub_eq_add_neg] at q
  exact q

theorem one_side {C : ℝ≥0 → I → I} {E : I → T.U.smooth} {B : T.U.BorelCalculus}
    (g : ShiftedWords B C E) {s h : ℝ≥0} (u : 0 < s) (d : 0 < h) (x : I →₀ ℂ) :
    size E (difference C s h x) ≤ (s : ℝ)⁻¹ * size E x := by
  unfold size
  rw [difference,LinearMap.smul_apply,Module.End.mul_apply,map_smul,
    Submodule.coe_smul_of_tower,shift_read g u,LinearMap.sub_apply,Module.End.one_apply,
    map_sub,shift_read g d]
  change ‖_ • B.read (heat s) ((WordEstimate.read E x - warm B
    (show 0 < (h : ℝ) from d) (WordEstimate.read E x) : T.U.smooth) : T.H)‖ ≤ _
  rw [Submodule.coe_sub]
  exact heat_difference B u d _

theorem side_bound : SideClaim := by
  intro T B I C E g s h u d m x
  rw [side,Module.End.mul_apply]
  refine (contract g u _).trans ?_
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ',Module.End.mul_apply,pow_succ',mul_assoc]
    exact (one_side g u d _).trans (mul_le_mul_of_nonneg_left ih (by positivity))

#print axioms SlabCoefficients.symbol_bound
#print axioms SlabCoefficients.heat_difference
#print axioms SlabCoefficients.one_side
#print axioms SlabCoefficients.side_bound
end SlabCoefficients
