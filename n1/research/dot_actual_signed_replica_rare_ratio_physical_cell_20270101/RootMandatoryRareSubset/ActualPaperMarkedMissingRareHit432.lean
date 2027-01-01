import Mathlib.Analysis.Complex.Exponential
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Exact finite positive subset envelope for the missing-regular
component in overlap_anchor_flags_jan01.md §3. Every such component
has a mandatory exceptional hit; sum only nonempty selections.
No independence of the interacting measure is used. The actual
nonnegative weighted hit roster and its source budget remain explicit. -/
namespace Step17Source.Occupied.Marked
open scoped BigOperators
variable {V:Type*}[DecidableEq V]
noncomputable section

private theorem actualPaperExpMinusOneBound432(z:ℝ):
    Real.exp z-1≤z*Real.exp z:=by
  have h:=mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-z)) (Real.exp_nonneg z)
  rw [←Real.exp_add,neg_add_cancel,Real.exp_zero] at h
  linarith

theorem actualPaperMandatoryRareSubset432 (s:Finset V)(w:V→ℝ)
    (hW:∀v∈s,0≤w v):
    ∑ t∈s.powerset.erase ∅,∏ v∈t,w v≤
      (∑v∈s,w v)*Real.exp (∑v∈s,w v):=by
  classical
  have hempty:(∅:Finset V)∈s.powerset:=by simp
  have ha:=Finset.sum_erase_add (s:=s.powerset) (f:=fun t:Finset V=>∏v∈t,w v) hempty
  simp only [Finset.prod_empty] at ha
  have hb:∑t∈s.powerset,∏v∈t,w v≤Real.exp (∑v∈s,w v):=by
    rw [←Finset.prod_one_add]
    calc
      ∏ v∈s,(1+w v) ≤ ∏ v∈s,Real.exp (w v) :=
        Finset.prod_le_prod (fun v hv=>add_nonneg zero_le_one (hW v hv))
          (fun v hv=>by simpa [add_comm] using Real.add_one_le_exp (w v))
      _ = _ := (Real.exp_sum s w).symm
  have h:=actualPaperExpMinusOneBound432 (∑v∈s,w v)
  linarith

theorem actualPaperMandatoryRareSubsetCover432 (s:Finset V)(w:V→ℝ)
    (m A B:ℝ)(hm:0≤m)(hA:0≤A)(hB:0≤B)
    (hW:∀v∈s,0≤w v)(hbudget:∑v∈s,w v≤A*m*B)
    (hspare:A*B≤1/8):
    ∑t∈s.powerset.erase ∅,∏ v∈t,w v≤
      A*m*B*Real.exp (m/8):=by
  have hs:0≤∑v∈s,w v:=Finset.sum_nonneg hW
  have hb:0≤A*m*B:=by positivity
  have hsmall:A*m*B≤m/8:=by
    have h:=mul_le_mul_of_nonneg_right hspare hm
    nlinarith
  exact (actualPaperMandatoryRareSubset432 s w hW).trans
    (mul_le_mul hbudget (Real.exp_le_exp.mpr (hbudget.trans hsmall)) (Real.exp_nonneg _) hb)

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualPaperMandatoryRareSubset432
#print axioms Step17Source.Occupied.Marked.actualPaperMandatoryRareSubsetCover432
