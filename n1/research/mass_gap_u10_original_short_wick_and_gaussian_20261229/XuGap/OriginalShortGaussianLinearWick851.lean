import XuGap.OriginalShortGaussianDiagRec851
namespace XuGap.NativeSchwartz
noncomputable section
open MeasureTheory
open scoped BigOperators
variable {ι:Type} [Fintype ι] [DecidableEq ι]
 (q:ι→ℝ)(hq:∀ i,0<q i)
/-- Actual ordinary linear slot on literal no-hole whitened coordinates. -/
def originalShortGaussianLinearForm851 (a z:ι→ℝ):ℝ:=∑ i,a i*z i
def originalShortGaussianLinearWord851 (pre:List ι)(F:List (ι→ℝ))(z:ι→ℝ):ℝ:=
  (F.map (fun a=>originalShortGaussianLinearForm851 a z)).prod*originalShortGaussianDiagWord851 q pre z
def originalShortGaussianLinearRead851 (pre:List ι)(F:List (ι→ℝ)):ℝ:=
  ∫ z:ι→ℝ,originalShortGaussianLinearWord851 q pre F z
omit [DecidableEq ι] in
/-- Exact finite multilinear expansion through the original coordinate
weights, preserving every ordered repeated slot and same Gaussian dose. -/
theorem originalShortGaussianLinearExpand851 (pre:List ι)(a:ι→ℝ)(F:List (ι→ℝ))(z:ι→ℝ):
    originalShortGaussianLinearWord851 q pre (a::F) z=
      ∑ i,a i*originalShortGaussianLinearWord851 q (i::pre) F z:=by
  simp only [originalShortGaussianLinearWord851,originalShortGaussianDiagWord851,List.map_cons,List.prod_cons,originalShortGaussianLinearForm851,Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  ring
include hq in
/-- Arbitrarily many fixed linear combinations of the same actual
Gaussian coordinates are integrable, including affine/source moments
after one uses finite expansion. No independent Wick assumption. -/
theorem originalShortGaussianLinearIntegrable851 (pre:List ι)(F:List (ι→ℝ)):
    Integrable (originalShortGaussianLinearWord851 q pre F):=by
  induction F generalizing pre with
  | nil=>
    have he:originalShortGaussianLinearWord851 q pre []=originalShortGaussianDiagWord851 q pre:=by
      funext z;simp [originalShortGaussianLinearWord851]
    rw [he]
    exact originalShortGaussianDiagIntegrable851 q hq pre
  | cons a F ih=>
    have he:originalShortGaussianLinearWord851 q pre (a::F)=
      (fun z=>∑ i,a i*originalShortGaussianLinearWord851 q (i::pre) F z):=
      funext (originalShortGaussianLinearExpand851 q pre a F)
    rw [he]
    exact integrable_finset_sum Finset.univ (fun i _=>(ih (i::pre)).const_mul (a i))
include hq in
/-- The exact finite expansion commutes with actual Gaussian integration
only after the above integrability proof, providing the unique
multilinear extension of coordinate Wick moments. -/
theorem originalShortGaussianLinearReadStep851 (pre:List ι)(a:ι→ℝ)(F:List (ι→ℝ)):
    originalShortGaussianLinearRead851 q pre (a::F)=
      ∑ i,a i*originalShortGaussianLinearRead851 q (i::pre) F:=by
  unfold originalShortGaussianLinearRead851
  simp_rw [originalShortGaussianLinearExpand851]
  rw [integral_finset_sum Finset.univ (fun i _=>(originalShortGaussianLinearIntegrable851 q hq (i::pre) F).const_mul (a i))]
  simp_rw [integral_const_mul]
theorem originalShortGaussianLinearReadBase851 (pre:List ι):
    originalShortGaussianLinearRead851 q pre []=originalShortGaussianDiagRead851 q pre:=by
  simpa [originalShortGaussianLinearWord851,originalShortGaussianLinearRead851] using originalShortGaussianDiagRead_actual851 q pre
#print axioms originalShortGaussianLinearExpand851
#print axioms originalShortGaussianLinearIntegrable851
#print axioms originalShortGaussianLinearReadStep851
#print axioms originalShortGaussianLinearReadBase851
end
end XuGap.NativeSchwartz
