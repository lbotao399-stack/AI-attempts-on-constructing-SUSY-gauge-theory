import ActualEllPhysicalFourierCoefficient432

/-! Literal actual ell cover Fourier reconstruction, using actual
closed-box torus descent, true reality and actual normalized
coefficient equality. No assumed Fourier representation or
finite keep replacement. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualPhysicalFlatSymbolEntry851
open scoped BigOperators

theorem actualEllTorusAbsSummable432
    (J:ℕ)(steps:List ActualOrdinaryHistoryStep)(hA:ActualHistUniformAdmission432 J steps)
    (hJ:1≤J)(κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)
    (row:ActualOrdinaryRowConstants)(hRow:ActualHistUniformRowChoice432 J κmin row)
    (a b:HistTwo):
    Summable (UnitAddTorus.mFourierCoeff
      (actualEllPhysicalTorus432 J steps hA hJ κmin hmin hκ row hRow a b)):=by
  have hEll:=actualDiagonalHistoryUniformEllCoverAbs432 J steps hA hJ κmin hmin hκ row hRow
  apply Summable.of_norm
  convert hEll a b using 1
  funext z
  rw [actualEllTorusCoeffPhysical432 J steps hA hJ κmin hmin hκ row hRow z a b,
    actualEllPhysicalComplexCoeffReal432 J steps hA hJ κmin hmin hκ row hRow z a b,
    Complex.norm_real]

theorem actualEllPhysicalFourierHasSum432
    (J:ℕ)(steps:List ActualOrdinaryHistoryStep)(hA:ActualHistUniformAdmission432 J steps)
    (hJ:1≤J)(κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)
    (row:ActualOrdinaryRowConstants)(hRow:ActualHistUniformRowChoice432 J κmin row)
    (a b:HistTwo)(p:ActualPhysicalClosedMomentum432):
    HasSum (fun z:LiftVector=>(actualOrdinaryStationaryEllCoeff steps row z a b:ℂ)*
      Complex.exp (Complex.I*(dotLift p.val z:ℂ)))
      (actualEllPhysicalBoxValue432 steps row a b p.val):=by
  have h:=UnitAddTorus.hasSum_mFourier_series_apply_of_summable
    (actualEllTorusAbsSummable432 J steps hA hJ κmin hmin hκ row hRow a b)
    (actualPhysicalTorusProject432 p)
  simp_rw [actualEllTorusCoeffPhysical432 J steps hA hJ κmin hmin hκ row hRow _ a b,
    actualEllPhysicalComplexCoeffReal432 J steps hA hJ κmin hmin hκ row hRow _ a b,
    actualPhysicalTorusCharacter432,smul_eq_mul] at h
  rw [actualEllPhysicalTorusRead432 J steps hA hJ κmin hmin hκ row hRow a b p] at h
  exact h

theorem actualEllPhysicalFourierTsum432
    (J:ℕ)(steps:List ActualOrdinaryHistoryStep)(hA:ActualHistUniformAdmission432 J steps)
    (hJ:1≤J)(κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)
    (row:ActualOrdinaryRowConstants)(hRow:ActualHistUniformRowChoice432 J κmin row)
    (a b:HistTwo)(p:ActualPhysicalClosedMomentum432):
    (∑' z:LiftVector,(actualOrdinaryStationaryEllCoeff steps row z a b:ℂ)*
      Complex.exp (Complex.I*(dotLift p.val z:ℂ)))=
      actualEllPhysicalBoxValue432 steps row a b p.val:=
  (actualEllPhysicalFourierHasSum432 J steps hA hJ κmin hmin hκ row hRow a b p).tsum_eq

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualEllPhysicalFourierHasSum432
