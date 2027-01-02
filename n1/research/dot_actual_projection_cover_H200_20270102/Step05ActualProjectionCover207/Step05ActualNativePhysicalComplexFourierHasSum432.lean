import ActualOldPhysicalSymbolCoverFourierUnified432

/-! Original physical closed-box Fourier inversion for complex entries.
No conjugate-reality assumption or real-part projection of the cover. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualPhysicalFlatSymbolEntry851
open Set
open scoped BigOperators

theorem rawTopNativePhysicalComplexFourierHasSum432(f:Momentum→ℂ)
    (hc:ContinuousOn f physicalMomentumBox)(hH:ActualPhysicalSymbolCoordSeam432 f)
    (hAbs:Summable (fun z:LiftVector=>‖actualPhysicalScalarComplexCoeff432 f z‖))
    (p:ActualPhysicalClosedMomentum432):
    HasSum (fun z:LiftVector=>actualPhysicalScalarComplexCoeff432 f z*
      Complex.exp (Complex.I*(dotLift p.val z:ℂ))) (f p.val):=by
  have hs:Summable (UnitAddTorus.mFourierCoeff (actualPhysicalSymbolTorus432 f hc hH)):=by
    apply Summable.of_norm
    simpa only [actualPhysicalSymbolTorusCoeff432 f hc hH] using hAbs
  have h:=UnitAddTorus.hasSum_mFourier_series_apply_of_summable hs (actualPhysicalTorusProject432 p)
  rw [actualPhysicalSymbolTorusRead432 f hc hH p] at h
  convert h using 1
  funext z
  rw [smul_eq_mul,actualPhysicalSymbolTorusCoeff432 f hc hH z,actualPhysicalTorusCharacter432]

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativePhysicalComplexFourierHasSum432
