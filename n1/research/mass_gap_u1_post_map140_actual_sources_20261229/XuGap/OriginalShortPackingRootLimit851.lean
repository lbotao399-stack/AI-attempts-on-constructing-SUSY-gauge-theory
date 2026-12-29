import XuGap.OriginalShortCountablePacking851
namespace XuGap.NativeSchwartz
noncomputable section
open scoped BigOperators
open Filter
variable {L X E:Type}[DecidableEq L][Fintype X][DecidableEq X][NormedAddCommGroup E][CompleteSpace E]
/- Every actual nonempty integrated component has a physical root
on its complete support. The actual original rooted/hit budget on
finite lists implies a summable global component roster at fixed
period. This is the only allowed volume factor in the fixed-volume
exponential continuation, not a local bound. -/
omit [DecidableEq L] in
theorem originalShortPackingRootSummable851
    (root:L→X)(w:L→ℝ)(hw:∀ l,0≤w l)(C:ℝ)
    (hRoot:∀ (U:Finset L) x,∑ l∈U.filter (fun l=>root l=x),w l≤C):
    Summable w:=by
  classical
  apply summable_of_sum_le hw (c:=(Fintype.card X:ℝ)*C)
  intro U
  have hmaps:U.toSet.MapsTo root Finset.univ.toSet:=fun _ _=>Finset.mem_univ _
  rw [←Finset.sum_fiberwise_of_maps_to hmaps]
  calc
    _≤∑ _x:X,C:=Finset.sum_le_sum fun x _=>hRoot U x
    _=_:=by simp
/-- Same component labels with original zero-on-incompatibility
coefficient; no independent normalization for subsets or cutoffs. -/
theorem originalShortPackingRootLimit851
    (root:L→X)(w:L→ℝ)(hw:∀ l,0≤w l)(C:ℝ)
    (hRoot:∀ (U:Finset L) x,∑ l∈U.filter (fun l=>root l=x),w l≤C)
    (A:Finset L→E)(hA:∀ s,‖A s‖≤∏ l∈s,w l):
    Tendsto (fun U:Finset L=>∑ s∈U.powerset,A s) Filter.atTop (nhds (∑' s,A s)):=
  originalShortCountablePackingLimit851 w hw
    (originalShortPackingRootSummable851 root w hw C hRoot) A hA
#print axioms originalShortPackingRootSummable851
#print axioms originalShortPackingRootLimit851
end
end XuGap.NativeSchwartz
