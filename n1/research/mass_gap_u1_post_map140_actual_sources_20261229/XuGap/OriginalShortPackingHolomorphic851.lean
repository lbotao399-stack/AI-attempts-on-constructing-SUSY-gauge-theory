import XuGap.OriginalShortPackingRootLimit851
import Mathlib.Analysis.Complex.LocallyUniformLimit
namespace XuGap.NativeSchwartz
noncomputable section
open scoped BigOperators
variable {L X:Type}[DecidableEq L][Fintype X][DecidableEq X]
/-- The integrated finite-selection coefficient family on the common
complex trial disk retains one actual component bound independent
of the trial parameter. Original fixed real charts and actual
component integrals supply each finite holomorphic coefficient.
The infinite physical component roster is then holomorphic, and
may be differentiated coefficientwise; no changing support disk. -/
theorem originalShortPackingHolomorphic851
    (root:L→X)(w:L→ℝ)(hw:∀ l,0≤w l)(C:ℝ)
    (hRoot:∀ (U:Finset L) x,∑ l∈U.filter (fun l=>root l=x),w l≤C)
    (A:Finset L→ℂ→ℂ)(D:Set ℂ)(hD:IsOpen D)
    (hHol:∀ s,DifferentiableOn ℂ (A s) D)
    (hA:∀ s z,z∈D→‖A s z‖≤∏ l∈s,w l):
    DifferentiableOn ℂ (fun z=>∑' s,A s z) D:=by
  have hW:=originalShortPackingRootSummable851 root w hw C hRoot
  have hnon(s:Finset L):0≤∏ l∈s,w l:=Finset.prod_nonneg fun l _=>hw l
  have hmaj:Summable (fun s:Finset L=>∏ l∈s,w l):=by
    have hh:=originalShortCountablePackingSummable851 w hw hW
      (fun s:Finset L=>∏ l∈s,w l) (fun s=>by rw [Real.norm_eq_abs,abs_of_nonneg (hnon s)])
    simpa only [Real.norm_eq_abs,abs_of_nonneg (hnon _)] using hh
  exact Complex.differentiableOn_tsum_of_summable_norm hmaj hHol hD hA
#print axioms originalShortPackingHolomorphic851
end
end XuGap.NativeSchwartz
