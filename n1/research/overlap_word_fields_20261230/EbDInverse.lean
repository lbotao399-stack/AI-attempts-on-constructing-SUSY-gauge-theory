import FdDomainDeriv
import EbTransfer

/-! A bounded symbol which is the inverse of one energy power on the cone. -/
noncomputable section
open Filter Topology Set
open scoped SchwartzMap ComplexConjugate
open GoT GoT.Theory FieldReconstruction InsertionEstimate ChiralValues GoT.CalculusLaws
namespace WordShift
variable {T : Theory}

def invSymbol (p : E4) : ℂ := 1 + Complex.I * ratio (EuclideanSpace.single 0 1) p

theorem inv_bdd : BddSymbol invSymbol :=
  add_bdd (const_bdd _) (mul_bdd (const_bdd _) (ratio_bdd _))

theorem inv_formula {p : E4} (h : p ∈ forwardCone) :
    invSymbol p = ((1 + p 0 : ℝ) : ℂ)⁻¹ := by
  rw [invSymbol,ratio,Set.indicator_of_mem h,time_phase,← mul_div_assoc,← mul_assoc,
    Complex.I_mul_I,neg_one_mul,Complex.ofReal_add,Complex.ofReal_one]
  have j : (0 : ℝ) < 1 + p 0 := by linarith [h.1]
  have e : (1 : ℂ) + p 0 ≠ 0 := by
    rw [← Complex.ofReal_one,← Complex.ofReal_add,ne_eq,Complex.ofReal_eq_zero]
    exact j.ne'
  field_simp

theorem cancel (B : T.U.BorelCalculus) (v : T.U.smooth) :
    B.read invSymbol (T.U.energy 1 v) = (v : T.H) := by
  have g := weak_deriv B (v := (v : T.H)) (z := (T.U.energy 1 v : T.H))
    (fun w => graph_symm 1 v w) 0
  have q (x : E4) : (T.U.gen x v : T.H) = B.read (ratio x) (T.U.energy 1 v) := by
    change fderiv ℝ (fun y => T.U.trans y (v : T.H)) 0 x = _
    rw [g.fderiv]
    exact Move.trans_zero T.U _
  unfold invSymbol
  rw [B.add _ _ (const_bdd _) (mul_bdd (const_bdd _) (ratio_bdd _)),B.one,
    B.smul _ _ (ratio_bdd _),ContinuousLinearMap.add_apply,ContinuousLinearMap.one_apply,
    ContinuousLinearMap.smul_apply,← q]
  simp only [PoincareRep.energy,pow_one,LinearMap.add_apply,Module.End.one_apply,
    PoincareRep.P,if_true,LinearMap.smul_apply,Submodule.coe_add,Submodule.coe_smul_of_tower]
  rw [neg_smul,add_assoc,neg_add_cancel,add_zero]

theorem pow_bdd (k : ℕ) : BddSymbol (fun p => invSymbol p ^ k) := by
  induction k with
  | zero => simp only [pow_zero]; exact const_bdd 1
  | succ k ih => simp only [pow_succ];exact mul_bdd ih inv_bdd

theorem cancel_pow (B : T.U.BorelCalculus) (k : ℕ) (v : T.U.smooth) :
    B.read (fun p => invSymbol p ^ k) (T.U.energy k v) = (v : T.H) := by
  induction k with
  | zero =>
    simp only [pow_zero,B.one,ContinuousLinearMap.one_apply]
    rfl
  | succ k ih =>
    simp only [pow_succ]
    rw [B.mul _ _ (pow_bdd k) inv_bdd,ContinuousLinearMap.mul_apply,
      Nat.add_comm k 1,sum_energy T 1 k,cancel,ih]

#print axioms WordShift.invSymbol
#print axioms WordShift.inv_bdd
#print axioms WordShift.inv_formula
#print axioms WordShift.cancel
#print axioms WordShift.pow_bdd
#print axioms WordShift.cancel_pow
end WordShift
