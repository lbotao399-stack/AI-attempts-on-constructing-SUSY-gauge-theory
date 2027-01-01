import B7ActualOldNativeIndexMod4Contact432

/-! Exact restricted original physical A massless contact numerator.
The actual gauge density is used, not a replaced law. Restricting to
the explicit tighter cutoff yields zero, with no extra admission
callback on its weighted integrand. -/
noncomputable section
namespace B7ActualOldOriginalObsGauge
open YM YM.CF YM.Lattice YM.CF.Lat YM.CF.Cube YM.CF.Index.Section
open XuGap.ActualFiniteSU2OverlapU01 LatticeGap Recon.Flux MeasureTheory
open scoped Matrix Matrix.Norms.L2Operator

def oldTightCutSet432 (n:ℕ)[NeZero n](ε:ℝ):Set (Config n):=
  {U|∀v:XuGap.ActualFiniteSU2OverlapU01.Site n,∀i j:Fin 4,i≠j→‖plaquette U v i j-(1:Mat2)‖≤ε}

theorem oldNativeRestrictedContactWeightZero432 (m B:Side)(e β a:ℝ)(b:Ample B e)
    (x:XuGap.ActualFiniteSU2OverlapU01.Site (CSide m B).val):
    (oldTightCutSet432 (CSide m B).val (e/2)).indicator
      (fun U=>(gaugeDensity β U:ℂ)*berezin U 0 (oldPlusContact a x))=0:=by
  classical
  funext U
  change (oldTightCutSet432 (CSide m B).val (e/2)).indicator
      (fun U=>(gaugeDensity β U:ℂ)*berezin U 0 (oldPlusContact a x)) U=0
  by_cases hU:U∈oldTightCutSet432 (CSide m B).val (e/2)
  · rw [Set.indicator_of_mem hU]
    by_cases hz:gaugeDensity β U=0
    · rw [hz,Complex.ofReal_zero,zero_mul]
    · rw [oldNativeFineIndexMod4ContactFund432 m B e β a b U x hz hU,mul_zero]
  · rw [Set.indicator_of_notMem hU]

theorem oldNativeRestrictedContactIntegralZero432(m B:Side)(e β a:ℝ)(b:Ample B e)
    (x:XuGap.ActualFiniteSU2OverlapU01.Site (CSide m B).val):
    ∫U,(oldTightCutSet432 (CSide m B).val (e/2)).indicator
      (fun U=>(gaugeDensity β U:ℂ)*berezin U 0 (oldPlusContact a x)) U ∂linkMeasure (CSide m B).val=0:=by
  rw [oldNativeRestrictedContactWeightZero432 m B e β a b x]
  change ∫U:Config (CSide m B).val,(0:ℂ) ∂linkMeasure (CSide m B).val=0
  simp
end B7ActualOldOriginalObsGauge
#print axioms B7ActualOldOriginalObsGauge.oldNativeRestrictedContactIntegralZero432
