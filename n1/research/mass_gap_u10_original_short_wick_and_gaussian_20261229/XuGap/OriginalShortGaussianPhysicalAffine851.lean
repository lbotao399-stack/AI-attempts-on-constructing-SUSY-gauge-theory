import XuGap.OriginalShortGaussianPhysicalFour851
import XuGap.OriginalShortGaussianAffine851
namespace XuGap.NativeSchwartz
noncomputable section
open MeasureTheory Matrix
open scoped BigOperators Matrix
variable {ι:Type} [Fintype ι] [DecidableEq ι]
/-- Literal arbitrary finite affine word in original Gaussian coordinates.
Pullback from the actual precision to the actual whitening, preserving
every source mean, the very same original Gaussian normalizer, and the
complete ordered list. Exact affine recurrence derives every moment. -/
theorem originalShortGaussianPhysicalAffine851
    (Q M:Matrix ι ι ℝ) (hM:M.det≠0) (hQ:star M*Q*M=1)
    {κ:Type} (B:Matrix κ ι ℝ) (μ:κ→ℝ) (L:List κ):
    (∫ x:ι→ℝ,(L.map (fun i=>μ i+B.mulVec x i)).prod*Real.exp (-originalRealQuadratic944 Q x/2))/
      (∫ x:ι→ℝ,Real.exp (-originalRealQuadratic944 Q x/2))=
     originalShortGaussianAffineRead851 (fun _:ι=>1) []
       (L.map (fun i=>(μ i,(B*M) i)))/
       originalShortGaussianDiagRead851 (fun _:ι=>1) []:=by
  let f:=fun x:ι→ℝ=>(L.map (fun i=>μ i+B.mulVec x i)).prod*Real.exp (-originalRealQuadratic944 Q x/2)
  let g:=fun x:ι→ℝ=>Real.exp (-originalRealQuadratic944 Q x/2)
  have hqm:=originalRealQuadraticMeas944 Q
  have hprod:Measurable (fun x:ι→ℝ=>(L.map (fun i=>μ i+B.mulVec x i)).prod):=by
    induction L with
    | nil=>simp
    | cons i L ih=>
      simp only [List.map_cons,List.prod_cons]
      exact (by fun_prop : Measurable (fun x:ι→ℝ=>μ i+B.mulVec x i)).mul ih
  have hf:StronglyMeasurable f:= (hprod.mul (by fun_prop)).stronglyMeasurable
  have hg:StronglyMeasurable g:=(by dsimp [g]; fun_prop : Measurable g).stronglyMeasurable
  change (∫ x,f x)/(∫ x,g x)=_
  rw [←originalCommonGaussianRatio944 M hM f g hf hg]
  have he(z:ι→ℝ):Real.exp (-originalRealQuadratic944 Q (M.toLin' z)/2)=
      originalShortGaussianDiagWeight851 (fun _=>1) z:=by
    unfold originalShortGaussianDiagWeight851
    rw [originalRealQuadraticCongr944,hQ,←Matrix.diagonal_one,
      originalRealQuadraticDiagonal944,←Real.exp_sum]
    congr 1
    rw [←Finset.sum_neg_distrib,Finset.sum_div]
    apply Finset.sum_congr rfl
    intro k _
    ring
  simp_rw [f,g,he,Matrix.toLin'_apply,Matrix.mulVec_mulVec]
  have hd:(∫ z:ι→ℝ,originalShortGaussianDiagWeight851 (fun _=>1) z)=
    originalShortGaussianDiagRead851 (fun _:ι=>1) []:=by
    simpa [originalShortGaussianDiagWord851] using originalShortGaussianDiagRead_actual851 (fun _ :ι=> (1:ℝ)) []
  rw [hd]
  congr 1
  unfold originalShortGaussianAffineRead851
  apply integral_congr_ae
  filter_upwards [] with z
  simp [originalShortGaussianAffineWord851,originalShortGaussianAffineForm851,originalShortGaussianLinearForm851,originalShortGaussianDiagWord851,Matrix.mulVec,dotProduct,List.map_map,Function.comp_def]
#print axioms originalShortGaussianPhysicalAffine851
end
end XuGap.NativeSchwartz
