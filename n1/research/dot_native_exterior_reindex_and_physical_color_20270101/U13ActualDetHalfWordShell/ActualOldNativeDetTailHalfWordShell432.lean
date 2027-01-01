import ActualOldNativeDetTailOrderedIntegralPrice432
import Mathlib.Analysis.SpecialFunctions.Pow.Real
/-! Determinant window-tail half coefficient shell sum on the
actual ordered words (future support mark inflation separate).
The endpoint is the true starting coordinate and repeated
intermediates remain. No ratio-chain substitution. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Matrix MeasureTheory Set XuGap.ActualPhysicalWindowResidual851
open scoped BigOperators
variable {G:Type}[Fintype G][DecidableEq G]
theorem actualOldNativeDetWordDistanceNonneg432
    (d:G→G→ℝ)(hd:∀i j,0≤d i j)(i j:G)(k:ℕ)(w:Fin k→G):
    0≤actualOldNativeDetWordDistance432 d i j k w:=by
  induction k generalizing i with
  | zero=>exact hd i j
  | succ k ih=>exact add_nonneg (hd i (w 0)) (ih (w 0) (fun a=>w a.succ))
theorem actualOldNativeDetWordShell432
    (d:G→G→ℝ)(η S:ℝ)(hη:0≤η)(hS:0≤S)(hd:∀i j,0≤d i j)
    (hShell:∀i:G,∑j:G,Real.exp (-η*d i j)≤S)
    (i j:G)(k:ℕ):
    (∑w:Fin k→G,Real.exp (-η*actualOldNativeDetWordDistance432 d i j k w))≤S^k:=by
  classical
  induction k generalizing i with
  | zero=>
    simp only [actualOldNativeDetWordDistance432,Fintype.sum_unique,pow_zero]
    exact Real.exp_le_one_iff.mpr (by nlinarith [mul_nonneg hη (hd i j)])
  | succ k ih=>
    let e:G×(Fin k→G)≃(Fin (k+1)→G):=Fin.consEquiv (fun _=>G)
    calc
      _=∑p:G×(Fin k→G),Real.exp (-η*actualOldNativeDetWordDistance432 d i j (k+1) (e p)):=
        (Fintype.sum_equiv e _ _ (fun _=>rfl)).symm
      _=∑x:G,Real.exp (-η*d i x)*(∑w:Fin k→G,Real.exp (-η*actualOldNativeDetWordDistance432 d x j k w)):=by
        simp only [Fintype.sum_prod_type,e,Fin.consEquiv,Equiv.coe_fn_mk,
          actualOldNativeDetWordDistance432,Fin.cons_zero,Fin.cons_succ]
        simp_rw [mul_add,Real.exp_add,←Finset.mul_sum]
      _≤∑x:G,Real.exp (-η*d i x)*S^k:=Finset.sum_le_sum (fun x _=>mul_le_mul_of_nonneg_left (ih x) (Real.exp_nonneg _))
      _≤S^(k+1):=by rw [←Finset.sum_mul,pow_succ'];exact mul_le_mul_of_nonneg_right (hShell i) (by positivity)
theorem actualOldNativeDetLeadingWordShell432
    (d:G→G→ℝ)(η S:ℝ)(hη:0≤η)(hS:0≤S)(hd:∀i j,0≤d i j)
    (hShell:∀i:G,∑j:G,Real.exp (-η*d i j)≤S)(i:G)(k:ℕ):
    (∑x:G,∑w:Fin k→G,Real.exp (-η*(d i x+actualOldNativeDetWordDistance432 d x i k w)))≤S^(k+1):=by
  simp_rw [mul_add,Real.exp_add,←Finset.mul_sum]
  calc
    _≤∑x:G,Real.exp (-η*d i x)*S^k:=Finset.sum_le_sum (fun x _=>
      mul_le_mul_of_nonneg_left (actualOldNativeDetWordShell432 d η S hη hS hd hShell x i k) (Real.exp_nonneg _))
    _≤_:=by rw [←Finset.sum_mul,pow_succ'];exact mul_le_mul_of_nonneg_right (hShell i) (by positivity)
theorem actualOldNativeDetTailHalfPriceFromIntegral432
    (f:ℝ→ℝ)(σ C D R:ℝ)(hC:0≤C)(hR:0≤R)(hD:0≤D)(hσ:0≤σ)(k:ℕ)
    (hI:|∫u in Ioi (0:ℝ),f u|≤C*R^k*Real.exp (-σ*D)):
    Real.sqrt |∫u in Ioi (0:ℝ),f u| *Real.exp (σ/4*D)≤
      Real.sqrt C*(Real.sqrt R)^k*Real.exp (-(σ/4)*D):=by
  have hh:=mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hI) (Real.exp_nonneg (σ/4*D))
  have he:Real.sqrt (C*R^k*Real.exp (-σ*D))=
      Real.sqrt C*(Real.sqrt R)^k*Real.exp (-σ*D/2):=by
    apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
    rw [Real.sq_sqrt (by positivity),mul_pow,mul_pow,Real.sq_sqrt hC]
    have hp:((Real.sqrt R)^k)^2=R^k:=by rw [pow_right_comm,Real.sq_sqrt hR]
    have hExp:(Real.exp (-σ*D/2))^2=Real.exp (-σ*D):=by
      rw [pow_two,←Real.exp_add];congr 1;ring
    rw [hp,hExp]
  rw [he] at hh
  refine hh.trans_eq ?_
  rw [mul_assoc,←Real.exp_add]
  congr 2
  ring
theorem actualOldNativeDetTailHalfShellFromIntegral432
    (A:Matrix G G ℝ)(O:NativeWindowRoster G)(d:G→G→ℝ)
    (σ C R S:ℝ)(hσ:0≤σ)(hC:0≤C)(hR:0≤R)(hS:0≤S)(hd:∀i j,0≤d i j)
    (hShell:∀i:G,∑j:G,Real.exp (-(σ/4)*d i j)≤S)
    (i:G)(k:ℕ)
    (hI:∀x:G,∀w:Fin k→G,
      |∫u in Ioi (0:ℝ),actualFirstWindowResolventWord432 A O u i x k w|≤
      C*R^k*Real.exp (-σ*(d i x+actualOldNativeDetWordDistance432 d x i k w))):
    (∑x:G,∑w:Fin k→G,Real.sqrt |∫u in Ioi (0:ℝ),actualFirstWindowResolventWord432 A O u i x k w| *
      Real.exp (σ/4*(d i x+actualOldNativeDetWordDistance432 d x i k w)))≤
       Real.sqrt C*S*(Real.sqrt R*S)^k:=by
  let D:=fun x w=>d i x+actualOldNativeDetWordDistance432 d x i k w
  have hD:∀x w,0≤D x w:=fun x w=>add_nonneg (hd i x) (actualOldNativeDetWordDistanceNonneg432 d hd x i k w)
  calc
    _≤∑x:G,∑w:Fin k→G,Real.sqrt C*(Real.sqrt R)^k*Real.exp (-(σ/4)*D x w):=
      Finset.sum_le_sum (fun x _=>Finset.sum_le_sum (fun w _=>
        actualOldNativeDetTailHalfPriceFromIntegral432 (fun u=>actualFirstWindowResolventWord432 A O u i x k w)
          σ C (D x w) R hC hR (hD x w) hσ k (hI x w)))
    _=Real.sqrt C*(Real.sqrt R)^k*(∑x:G,∑w:Fin k→G,Real.exp (-(σ/4)*D x w)):=by simp_rw [←Finset.mul_sum]
    _≤Real.sqrt C*(Real.sqrt R)^k*S^(k+1):=mul_le_mul_of_nonneg_left
      (actualOldNativeDetLeadingWordShell432 d (σ/4) S (by positivity) hS hd hShell i k) (by positivity)
    _=_:=by rw [mul_pow,pow_succ];ring
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeDetWordDistanceNonneg432
#print axioms Step17Source.Occupied.Marked.actualOldNativeDetWordShell432
#print axioms Step17Source.Occupied.Marked.actualOldNativeDetLeadingWordShell432
#print axioms Step17Source.Occupied.Marked.actualOldNativeDetTailHalfPriceFromIntegral432
#print axioms Step17Source.Occupied.Marked.actualOldNativeDetTailHalfShellFromIntegral432
