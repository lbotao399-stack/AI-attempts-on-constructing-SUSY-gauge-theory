import ActualOldPhysicalRatioArbitraryColorChain432

/-! Same full physical ratio chain of arbitrary actual length.
The original complete numbered color occurrences are summed
as the literal all-nonempty-subset Mayer sum; n+2 positions
are not replaced by 9 or 81 labels. Actual graph/support/
role and complete physical all-subset roster receipt remains.
Source-only. -/
namespace XuGap.ActualGeneratedComponentIntegrated851
open Matrix
open scoped Matrix BigOperators
noncomputable section
local notation "I"=>Fin 3
local notation "Mat"=>Matrix I I ℝ

/-- Complete all-color nonempty Mayer block for one
actual fixed physical ordered list of adjacent matrices. -/
def actualOldRatioListColorMayer432(L:List Mat)(z w:I→ℝ)(κ:ℂ):ℂ:=
  actualOldNonemptyMayerSubset432
    (Finset.univ:Finset (Fin(L.length+1)→I))
      (fun c=>Complex.exp (κ*(actualOldFullRatioListColorTerm432 L z w c:ℂ))-1)

theorem actualOldRatioListColorMayerExact432(L:List Mat)(z w:I→ℝ)(κ:ℂ):
    actualOldRatioListColorMayer432 L z w κ=
      Complex.exp (κ*(dotProduct z (L.prod*ᵥw):ℝ))-1:=by
  unfold actualOldRatioListColorMayer432
  rw [actualOldMayerNonemptyExpEq432,←Finset.mul_sum]
  congr 2
  exact_mod_cast actualOldFullRatioListColorTermSum432 L z w

theorem actualOldRatioListColorMayerMove432(O:Mat)(L:List(Mat×Mat))
    (h:actualOldRatioChainOrthogonal432 O L)(z w:I→ℝ)(κ:ℂ):
    let Olast:=actualOldRatioChainLastRotation432 O L
    let A:=actualOldRatioChainMatrices432 L
    let A':=actualOldRatioChainMovedMatrices432 O L
    actualOldRatioListColorMayer432 A' (O*ᵥz) (Olast*ᵥw) κ=
      actualOldRatioListColorMayer432 A z w κ:=by
  intro Olast A A'
  rw [actualOldRatioListColorMayerExact432,actualOldRatioListColorMayerExact432]
  have he:=actualOldFullRatioListColorSumMove432 O L h z w
  simp only [actualOldFullRatioListColorTermSum432] at he
  rw [he]

theorem actualOldRatioListColorMayerAnti432(O:Mat)(L:List(Mat×Mat))
    (h:actualOldRatioChainOrthogonal432 O L)(z w:I→ℝ)(κ:ℂ):
    let Olast:=actualOldRatioChainLastRotation432 O L
    let A:=actualOldRatioChainMatrices432 L
    let A':=actualOldRatioChainMovedMatrices432 O L
    actualOldRatioListColorMayer432 A' (O*ᵥz) (Olast*ᵥw) (star κ)=
      star(actualOldRatioListColorMayer432 A z w κ):=by
  intro Olast A A'
  rw [actualOldRatioListColorMayerMove432 O L h,
    actualOldRatioListColorMayerExact432,actualOldRatioListColorMayerExact432]
  simp [←Complex.exp_conj,map_mul,map_sub,Complex.conj_ofReal]

end
end XuGap.ActualGeneratedComponentIntegrated851
