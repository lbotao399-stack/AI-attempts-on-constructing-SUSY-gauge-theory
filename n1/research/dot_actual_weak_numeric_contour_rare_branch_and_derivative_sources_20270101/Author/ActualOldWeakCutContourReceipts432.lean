import ActualOldFullContourWeakMoment432

/-! Actual contour supplies all complete same-level/mixed weak-cut
difference moments from the same original Fourier coefficient cap.
The mixed physical path Lz−r has length at most L|z|_1+2L;
its long tail is therefore exp(−η R0/(2L)+η), not a falsely
shortened or unweighted route. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualPhysicalFlatSymbolEntry851 XuGap.ActualNativeCanonicalLiftPath851
noncomputable section
open scoped BigOperators

theorem actualOldContourAbsoluteSummable432{A D:Type}(sym:FlatSymbol A D)(η K:ℝ)
    (hη:0<η)(hK:0≤K)
    (hc:∀z a b,|actualPhysicalFourierCoefficient sym z a b|≤
      K*Real.exp (-η*((canonicalRoute z).length:ℝ)))(a:A)(b:D):
    Summable (fun z:LiftVector=>|actualPhysicalFourierCoefficient sym z a b|):=by
  apply Summable.of_norm_bounded ((actualOldFullLiftGeom432 η hη).1.mul_left K)
  intro z
  simpa [Real.norm_eq_abs] using hc z a b

theorem actualOldSameLevelContourWeakReceipt432{A D:Type}(sym:FlatSymbol A D)(η K:ℝ)
    (hη:0<η)(hK:0≤K)
    (hc:∀z a b,|actualPhysicalFourierCoefficient sym z a b|≤
      K*Real.exp (-η*((canonicalRoute z).length:ℝ)))
    (r:ℕ)(δ:ℝ)(hδ:0≤δ)(a:A)(b:D):
    Summable (actualOldSameLevelDiffWeight432 sym a b r δ)∧
    (∑'z:LiftVector,actualOldSameLevelDiffWeight432 sym a b r δ z)≤
      2*K*(δ*(2/η)+Real.exp (-(η/2)*(r:ℝ)))*actualOldGeometricRootCap432 (η/2):=by
  simpa [actualOldSameLevelDiffWeight432] using
    actualOldGeneralExponentialPathDifferenceCap432 η K 1 0 hη hK (by norm_num) (by norm_num)
      (fun z=>(canonicalRoute z).length) (by intro z;simp)
      (fun z=>|actualPhysicalFourierCoefficient sym z a b|)
      (fun _=>abs_nonneg _) (fun z=>hc z a b) r δ hδ (by norm_num)

theorem actualOldMixedPathLengthUpper432(step:ActualOrdinaryHistoryStep)(r:MidResidue step.L)
    (z:LiftVector):
    (canonicalRoute (registeredMixedDisplacement step.L (actualCenteredMidResidue step.L r) z)).length≤
      step.L*(canonicalRoute z).length+2*step.L:=by
  rw [canonicalRoute_length,canonicalRoute_length,Finset.mul_sum]
  have hsum:(∑i:Fin 4,
    ((registeredMixedDisplacement step.L (actualCenteredMidResidue step.L r) z) i).natAbs)≤
      ∑i:Fin 4,step.L*(z i).natAbs+(step.L/2):=by
    apply Finset.sum_le_sum
    intro i _
    unfold registeredMixedDisplacement
    have hR:((actualCenteredMidResidue step.L r) i).natAbs≤step.L/2:=by
      unfold actualCenteredMidResidue
      have hi:=(r i).isLt
      omega
    exact (Int.natAbs_sub_le _ _).trans (by
      rw [Int.natAbs_mul,Int.natAbs_natCast]
      exact Nat.add_le_add_left hR _)
  refine hsum.trans ?_
  rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul]
  norm_num
  omega

variable (S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)

theorem actualOldMixedContourWeakReceipt432(η K:ℝ)(hη:0<η)(hK:0≤K)
    (hc:∀r z a b,actualOldMixedCoeffWeight432 S step row r z a b≤
      K/(step.L:ℝ)^2*Real.exp (-η*((canonicalRoute z).length:ℝ)))
    (R0:ℕ)(δ:ℝ)(hδ:0≤δ)(r:MidResidue step.L)(a b:HistDoubledTwo):
    Summable (actualOldMixedDiffWeight432 S step row r a b R0 δ)∧
      (∑'z:LiftVector,actualOldMixedDiffWeight432 S step row r a b R0 δ z)≤
      2*(K/(step.L:ℝ)^2)*
        (δ*(2*(step.L:ℝ)/η+2*step.L)+Real.exp (-(η/2)*((R0:ℝ)-2*step.L)/step.L))*
        actualOldGeometricRootCap432 (η/2):=by
  have hL:0<(step.L:ℝ):=by exact_mod_cast step.hL
  exact actualOldGeneralExponentialPathDifferenceCap432 η (K/(step.L:ℝ)^2)
    step.L (2*step.L) hη (by positivity) hL.le (by positivity)
    (fun z=>(canonicalRoute (registeredMixedDisplacement step.L (actualCenteredMidResidue step.L r) z)).length)
    (fun z=>by exact_mod_cast actualOldMixedPathLengthUpper432 step r z)
    (fun z=>actualOldMixedCoeffWeight432 S step row r z a b)
    (fun _=>abs_nonneg _) (fun z=>hc r z a b) R0 δ hδ hL

end
end Step17Source.Occupied.Marked
