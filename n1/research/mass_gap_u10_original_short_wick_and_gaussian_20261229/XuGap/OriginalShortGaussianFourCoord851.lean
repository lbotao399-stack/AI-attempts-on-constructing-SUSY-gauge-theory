import XuGap.OriginalShortGaussianPairChoices851
namespace XuGap.NativeSchwartz
noncomputable section
variable {ι:Type} [Fintype ι] [DecidableEq ι]
 (q:ι→ℝ)(hq:∀ i,0<q i)
def originalShortGaussianDelta851 (i j:ι):ℝ:=if j=i then (q i)⁻¹ else 0
include hq in
theorem originalShortGaussianTwoCoord851 (i j:ι):
    originalShortGaussianDiagRead851 q [i,j]=originalShortGaussianDelta851 q i j*originalShortGaussianDiagRead851 q []:=by
  rw [originalShortGaussianWickStep851 q hq i [j]]
  by_cases h:i=j
  · simp [originalShortPairChoices851,originalShortGaussianDelta851,h]
  · simp [originalShortPairChoices851,originalShortGaussianDelta851,h,Ne.symm h]
include hq in
/-- Exact actual Gaussian four-coordinate Wick moment. All three pair
partitions appear, including repeated-coordinate cases. Original
normalizer remains, and there is no fitted Wick read. -/
theorem originalShortGaussianFourCoord851 (i j k l:ι):
    originalShortGaussianDiagRead851 q [i,j,k,l]=
      (originalShortGaussianDelta851 q i j*originalShortGaussianDelta851 q k l+
        originalShortGaussianDelta851 q i k*originalShortGaussianDelta851 q j l+
        originalShortGaussianDelta851 q i l*originalShortGaussianDelta851 q j k)*originalShortGaussianDiagRead851 q []:=by
  rw [originalShortGaussianWickStep851 q hq i [j,k,l]]
  simp only [originalShortPairChoices851,List.map_nil,List.map_cons,List.sum_nil,List.sum_cons,add_zero]
  change originalShortGaussianDelta851 q i j*originalShortGaussianDiagRead851 q [k,l]+
    (originalShortGaussianDelta851 q i k*originalShortGaussianDiagRead851 q [j,l]+
     originalShortGaussianDelta851 q i l*originalShortGaussianDiagRead851 q [j,k])=_
  simp_rw [originalShortGaussianTwoCoord851 q hq]
  ring
#print axioms originalShortGaussianTwoCoord851
#print axioms originalShortGaussianFourCoord851
end
end XuGap.NativeSchwartz
