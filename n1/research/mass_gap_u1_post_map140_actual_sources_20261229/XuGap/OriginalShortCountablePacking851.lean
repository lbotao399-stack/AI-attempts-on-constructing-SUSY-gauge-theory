import XuGap.OriginalShortMandatoryGenerator851
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecificLimits.Normed
namespace XuGap.NativeSchwartz
noncomputable section
open scoped BigOperators
open Filter
variable {L E:Type}[DecidableEq L][NormedAddCommGroup E][CompleteSpace E]
/- Finite selection sums with the actual integrated component labels,
not an artificial sum of arbitrary raw independent Wick words.
The norm bound is the original component coefficient budget; a
forbidden packing is represented by zero. -/
omit [DecidableEq L] [CompleteSpace E] in
theorem originalShortCountablePackingFinite851
    (w:L→ℝ)(hw:∀ l,0≤w l)(A:Finset L→E)
    (hA:∀ s,‖A s‖≤∏ l∈s,w l)(U:Finset L):
    ∑ s∈U.powerset,‖A s‖≤Real.exp (∑ l∈U,w l):=by
  calc
    _≤∑ s∈U.powerset,∏ l∈s,w l:=Finset.sum_le_sum fun s _=>hA s
    _=∏ l∈U,(1+w l):=(Finset.prod_one_add (f:=w) U).symm
    _≤∏ l∈U,Real.exp (w l):=Finset.prod_le_prod (fun l _=>by linarith [hw l])
      (fun l _=>by simpa [add_comm] using Real.add_one_le_exp (w l))
    _=_:=by rw [Real.exp_sum]
/- Original fixed period global integrated packing is absolutely
summable from the true local integrated hit budget. The finite
volume may appear here, and nowhere in the rooted local bound. -/
omit [CompleteSpace E] in
theorem originalShortCountablePackingSummable851
    (w:L→ℝ)(hw:∀ l,0≤w l)(hW:Summable w)(A:Finset L→E)
    (hA:∀ s,‖A s‖≤∏ l∈s,w l):
    Summable (fun s:Finset L=>‖A s‖):=by
  apply summable_of_sum_le (fun _=>norm_nonneg _) (c:=Real.exp (∑' l,w l))
  intro S
  let U:=S.biUnion id
  have hS:S⊆U.powerset:=by
    intro s hs
    apply Finset.mem_powerset.mpr
    intro l hl
    exact Finset.mem_biUnion.mpr ⟨s,hs,hl⟩
  calc
    _≤∑ s∈U.powerset,‖A s‖:=Finset.sum_le_sum_of_subset_of_nonneg hS (fun _ _ _=>norm_nonneg _)
    _≤Real.exp (∑ l∈U,w l):=originalShortCountablePackingFinite851 w hw A hA U
    _≤_:=Real.exp_le_exp.mpr (hW.sum_le_tsum U (fun l _=>hw l))
/-- Actual finite physical label truncations exhaust all finite
selected packings. No fixed cut length or omitted chosen variant
remains in the limit. -/
theorem originalShortPackingPowersetCofinal851:
    Tendsto (fun U:Finset L=>U.powerset) Filter.atTop Filter.atTop:=by
  apply tendsto_atTop.2
  intro S
  filter_upwards [eventually_ge_atTop (S.biUnion id)] with U hU
  intro s hs
  apply Finset.mem_powerset.mpr
  intro l hl
  exact hU (Finset.mem_biUnion.mpr ⟨s,hs,hl⟩)
/-- Full actual finite-selection gas is the coefficientwise limit of
the finite truncations of the *same* locally completed generator. -/
theorem originalShortCountablePackingLimit851
    (w:L→ℝ)(hw:∀ l,0≤w l)(hW:Summable w)(A:Finset L→E)
    (hA:∀ s,‖A s‖≤∏ l∈s,w l):
    Tendsto (fun U:Finset L=>∑ s∈U.powerset,A s) Filter.atTop (nhds (∑' s,A s)):=by
  have hnorm:=originalShortCountablePackingSummable851 w hw hW A hA
  have hsum:Summable A:=hnorm.of_norm
  exact hsum.hasSum.comp originalShortPackingPowersetCofinal851
#print axioms originalShortCountablePackingFinite851
#print axioms originalShortCountablePackingSummable851
#print axioms originalShortPackingPowersetCofinal851
#print axioms originalShortCountablePackingLimit851
end
end XuGap.NativeSchwartz
