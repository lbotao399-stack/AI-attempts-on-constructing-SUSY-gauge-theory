import XuGap.OriginalShortGaussianLinearWick851
namespace XuGap.NativeSchwartz
noncomputable section
open MeasureTheory
open scoped BigOperators
variable {ι:Type} [Fintype ι] [DecidableEq ι]
 (q:ι→ℝ)(hq:∀ i,0<q i)
/-- Actual affine noise slot: original deterministic mean plus the
linear actual diagonalized Gaussian field, not a new fitted source. -/
def originalShortGaussianAffineForm851 (a:ℝ×(ι→ℝ))(z:ι→ℝ):ℝ:=a.1+originalShortGaussianLinearForm851 a.2 z
def originalShortGaussianAffineWord851 (pre:List ι)(F:List (ℝ×(ι→ℝ)))(z:ι→ℝ):ℝ:=
  (F.map (fun a=>originalShortGaussianAffineForm851 a z)).prod*originalShortGaussianDiagWord851 q pre z
def originalShortGaussianAffineRead851 (pre:List ι)(F:List (ℝ×(ι→ℝ))):ℝ:=
  ∫ z:ι→ℝ,originalShortGaussianAffineWord851 q pre F z
omit [DecidableEq ι] in
theorem originalShortGaussianAffineExpand851 (pre:List ι)(a:ℝ×(ι→ℝ))(F:List (ℝ×(ι→ℝ)))(z:ι→ℝ):
    originalShortGaussianAffineWord851 q pre (a::F) z=
      a.1*originalShortGaussianAffineWord851 q pre F z+
      ∑ i,a.2 i*originalShortGaussianAffineWord851 q (i::pre) F z:=by
  simp only [originalShortGaussianAffineWord851,originalShortGaussianAffineForm851,originalShortGaussianDiagWord851,List.map_cons,List.prod_cons,originalShortGaussianLinearForm851,add_mul,Finset.sum_mul,Finset.mul_sum]
  congr 1
  · ring
  · apply Finset.sum_congr rfl
    intro i hi
    ring
include hq in
theorem originalShortGaussianAffineIntegrable851 (pre:List ι)(F:List (ℝ×(ι→ℝ))):
    Integrable (originalShortGaussianAffineWord851 q pre F):=by
  induction F generalizing pre with
  | nil=>
    have he:originalShortGaussianAffineWord851 q pre []=originalShortGaussianDiagWord851 q pre:=by
      funext z;simp [originalShortGaussianAffineWord851]
    rw [he]
    exact originalShortGaussianDiagIntegrable851 q hq pre
  | cons a F ih=>
    have he:originalShortGaussianAffineWord851 q pre (a::F)=
      (fun z=>a.1*originalShortGaussianAffineWord851 q pre F z+∑ i,a.2 i*originalShortGaussianAffineWord851 q (i::pre) F z):=
      funext (originalShortGaussianAffineExpand851 q pre a F)
    rw [he]
    exact ((ih pre).const_mul a.1).add (integrable_finset_sum Finset.univ (fun i _=>(ih (i::pre)).const_mul (a.2 i)))
include hq in
/-- Exact all fixed finite affine moments of the original same Gaussian
law by linear expansion and its actual normalized coordinate moments.
The deterministic mean term is retained rather than set to zero. -/
theorem originalShortGaussianAffineReadStep851 (pre:List ι)(a:ℝ×(ι→ℝ))(F:List (ℝ×(ι→ℝ))):
    originalShortGaussianAffineRead851 q pre (a::F)=
      a.1*originalShortGaussianAffineRead851 q pre F+
      ∑ i,a.2 i*originalShortGaussianAffineRead851 q (i::pre) F:=by
  unfold originalShortGaussianAffineRead851
  simp_rw [originalShortGaussianAffineExpand851]
  rw [integral_add ((originalShortGaussianAffineIntegrable851 q hq pre F).const_mul a.1)
    (integrable_finset_sum Finset.univ (fun i _=>(originalShortGaussianAffineIntegrable851 q hq (i::pre) F).const_mul (a.2 i)))]
  rw [integral_finset_sum Finset.univ (fun i _=>(originalShortGaussianAffineIntegrable851 q hq (i::pre) F).const_mul (a.2 i))]
  simp_rw [integral_const_mul]
theorem originalShortGaussianAffineReadBase851 (pre:List ι):
    originalShortGaussianAffineRead851 q pre []=originalShortGaussianDiagRead851 q pre:=by
  simpa [originalShortGaussianAffineWord851,originalShortGaussianAffineRead851] using originalShortGaussianDiagRead_actual851 q pre
#print axioms originalShortGaussianAffineExpand851
#print axioms originalShortGaussianAffineIntegrable851
#print axioms originalShortGaussianAffineReadStep851
#print axioms originalShortGaussianAffineReadBase851
end
end XuGap.NativeSchwartz
