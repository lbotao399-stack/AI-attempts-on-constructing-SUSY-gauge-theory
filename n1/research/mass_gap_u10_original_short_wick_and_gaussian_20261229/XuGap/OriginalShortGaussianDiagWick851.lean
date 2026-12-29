import XuGap.OriginalShortGaussianOneWick851
import Mathlib.MeasureTheory.Integral.Pi
namespace XuGap.NativeSchwartz
noncomputable section
open MeasureTheory
open scoped BigOperators
variable {ι:Type} [Fintype ι] [DecidableEq ι]
 (q:ι→ℝ)(hq:∀ i,0<q i)
/-- The literal diagonal Gaussian factor on the actual finite no-hole
coordinate roster, not a chosen independent covariance. -/
def originalShortGaussianDiagWeight851 (z:ι→ℝ):ℝ:=∏ i,Real.exp (-(q i/2)*(z i)^2)
def originalShortGaussianDiagWord851 (L:List ι)(z:ι→ℝ):ℝ:=(L.map z).prod*originalShortGaussianDiagWeight851 q z
theorem originalShortGaussianDiagFactor851 (L:List ι)(z:ι→ℝ):
    originalShortGaussianDiagWord851 q L z=
      ∏ i,z i^(L.count i)*Real.exp (-(q i/2)*(z i)^2):=by
  unfold originalShortGaussianDiagWord851 originalShortGaussianDiagWeight851
  rw [Finset.prod_mul_distrib,Finset.prod_list_map_count]
  congr 1
  apply Finset.prod_subset (Finset.subset_univ _)
  intro i hi hn
  rw [List.count_eq_zero_of_not_mem]
  · simp
  · exact fun h=>hn (List.mem_toFinset.mpr h)
include hq in
/-- All actual repeated-coordinate finite moments are integrable, by
literal product of the one-dimensional polynomial Gaussian factors. -/
theorem originalShortGaussianDiagIntegrable851 (L:List ι):Integrable (originalShortGaussianDiagWord851 q L):=by
  let f:=fun i:ι=>fun x:ℝ=>x^(L.count i)*Real.exp (-(q i/2)*x^2)
  have he:originalShortGaussianDiagWord851 q L=(fun z=>∏ i,f i (z i)):=funext (originalShortGaussianDiagFactor851 q L)
  rw [he]
  exact Integrable.fintype_prod (fun i=>originalShortGaussianPowIntegrable851 (q i) (hq i) (L.count i))
/-- Actual Fubini factorization with full finite-volume normalizer;
all repeated labels counted in the actual ordered slot list. -/
theorem originalShortGaussianDiagMoment851 (L:List ι):
    ∫ z:ι→ℝ,originalShortGaussianDiagWord851 q L z=
      ∏ i,originalShortGaussianOneMoment851 (q i) (L.count i):=by
  let f:=fun i:ι=>fun x:ℝ=>x^(L.count i)*Real.exp (-(q i/2)*x^2)
  have he:originalShortGaussianDiagWord851 q L=(fun z=>∏ i,f i (z i)):=funext (originalShortGaussianDiagFactor851 q L)
  rw [he,integral_fintype_prod_eq_prod ι (E:=fun _=>ℝ) f]
  rfl
#print axioms originalShortGaussianDiagFactor851
#print axioms originalShortGaussianDiagIntegrable851
#print axioms originalShortGaussianDiagMoment851
end
end XuGap.NativeSchwartz
