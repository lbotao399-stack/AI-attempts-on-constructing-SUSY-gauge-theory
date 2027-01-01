import ActualOldRatioOriginalSymDefectWeightCap432

/-! Actual window exterior decay feeds the literal original ratio.
Actual A, own-window Rtilde, inverse A and source j remain one
full selected affine table. Source-only. -/
namespace XuGap.ActualSelectedWindowMean851
open Matrix ActualPhysicalWindowResidual851 ActualSelectedCovarianceDerived851
  ActualPhysicalWindowDecay851 ActualPrincipalPathPower851 ActualRowColQuadratic851
open scoped BigOperators
noncomputable section
variable {G:Type*}[Fintype G][DecidableEq G]

theorem actualOldRatioWeightCapLowerRate432
    (d:G→G→ℝ)(s t a:ℝ)(hst:s≤t)(hd:∀i j,0≤d i j)
    (F:Matrix G G ℝ)
    (hF:rowCap (weightAbs d t F) a ∧ colCap (weightAbs d t F) a):
    rowCap (weightAbs d s F) a ∧ colCap (weightAbs d s F) a:=by
  have he:∀i j,|weightAbs d s F i j|≤|weightAbs d t F i j|:=by
    intro i j
    rw [abs_of_nonneg (weightAbsNonneg _ _ _ _ _),abs_of_nonneg (weightAbsNonneg _ _ _ _ _)]
    unfold weightAbs
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hst (hd i j))) (abs_nonneg _)
  exact ⟨fun i=>(Finset.sum_le_sum (fun j _=>he i j)).trans (hF.1 i),
    fun j=>(Finset.sum_le_sum (fun i _=>he i j)).trans (hF.2 j)⟩

theorem actualOldRatioWindowDecayToSymAndMean432
    (A:Matrix G G ℝ)(hA:A.PosDef)(O:NativeWindowRoster G)(j:G→ℝ)
    (d:G→G→ℝ)(s R a b k B:ℝ)(hs:0≤s)(ha:0≤a)(hb:0≤b)(hk:0≤k)(hB:0≤B)
    (htri:∀i j k,d i j≤d i k+d k j)(hsym:∀i j,d i j=d j i)(hd:∀i j,0≤d i j)
    (hmargin:∀i j,j∉O.patch i→R≤d j i)
    (hA2:rowCap (weightAbs d (2*s) A) a ∧ colCap (weightAbs d (2*s) A) a)
    (hR2:rowCap (weightAbs d (2*s) (actualRtilde A O 0)) b ∧
      colCap (weightAbs d (2*s) (actualRtilde A O 0)) b)
    (hI:rowCap (weightAbs d s A⁻¹) k ∧ colCap (weightAbs d s A⁻¹) k)
    (hj:∀x,|j x|≤B):
    let ε:=Real.exp (-s*R)*(a*b)
    let δ:=(ε+a*ε*k)/2
    (rowCap (weightAbs d s (A*actualSymCovariance A O-1)) δ ∧
      colCap (weightAbs d s (A*actualSymCovariance A O-1)) δ) ∧
    (∀ x,|(A *ᵥ actualFullMean A O j+j) x|≤a*ε*k*B):=by
  let ε:=Real.exp (-s*R)*(a*b)
  have hε:0≤ε:=by dsimp [ε];positivity
  have hA2R:∀i,∑j:G,weightAbs d (2*s) (A+0•(1:Matrix G G ℝ)) i j≤a:=by
    simpa using (actualWeightPriceRow d (2*s) a A).mpr hA2.1
  have hA2C:∀j,∑i:G,weightAbs d (2*s) (A+0•(1:Matrix G G ℝ)) i j≤a:=by
    simpa using (actualWeightPriceCol d (2*s) a A).mpr hA2.2
  have hD0:=actualWeightedResidualRowCol A hA O 0 (by norm_num) d s R a b hs ha hb
    htri hmargin hA2R hA2C
      ((actualWeightPriceRow _ _ _ _).mpr hR2.1)
      ((actualWeightPriceCol _ _ _ _).mpr hR2.2)
  have hD:rowCap (weightAbs d s (actualDefect A O 0)) ε ∧
      colCap (weightAbs d s (actualDefect A O 0)) ε:=
    ⟨(actualWeightPriceRow _ _ _ _).mp hD0.1,
      (actualWeightPriceCol _ _ _ _).mp hD0.2⟩
  have hA1:=actualOldRatioWeightCapLowerRate432 d s (2*s) a (by linarith) hd A hA2
  have hA0:=actualWeightedToRowCol A d s a hs hd
    ((actualWeightPriceRow _ _ _ _).mpr hA1.1) ((actualWeightPriceCol _ _ _ _).mpr hA1.2)
  have hI0:=actualWeightedToRowCol A⁻¹ d s k hs hd
    ((actualWeightPriceRow _ _ _ _).mpr hI.1) ((actualWeightPriceCol _ _ _ _).mpr hI.2)
  have hD1:=actualWeightedToRowCol (actualDefect A O 0) d s ε hs hd
    ((actualWeightPriceRow _ _ _ _).mpr hD.1) ((actualWeightPriceCol _ _ _ _).mpr hD.2)
  exact ⟨actualOldRatioOriginalSymDefectWeightCap432 A hA O d s a k ε hs ha hk hε
    htri hsym hA1 hI hD,
    fun x=>actualOriginalMeanResidualBound A hA O j a k ε B ha hk hε hB
      hA0.1 hI0.1 hD1.2 hj x⟩

end
end XuGap.ActualSelectedWindowMean851
#print axioms XuGap.ActualSelectedWindowMean851.actualOldRatioWindowDecayToSymAndMean432
