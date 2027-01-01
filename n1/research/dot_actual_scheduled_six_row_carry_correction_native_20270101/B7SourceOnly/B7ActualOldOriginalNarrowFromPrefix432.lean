import TrialShift.Narrow
import B7ActualOldVacuumPrefixDisplacementMatch432

/-! Original actual restriction of a smaller history by K steps.
Its prefix displacement and matched bare equality are literal original
fit receipts, not inferred from a continuous arbitrary function. -/
noncomputable section
open Set Filter LatticeGap LatticeDag LatticeDag.Energy

namespace B7ActualOldVacuumShift
variable {fam:CouplingFamily}{l K:ℕ}{C:ℝ}

theorem actual_original_narrow
    (hc:0<C)(width:fam.lo+4*C≤fam.hi)
    (prefix:ℕ→ℕ→ℝ→ℝ)
    (hCont:∀ᶠ i in atTop,∀ᶠ N in atTop,ContinuousOn (prefix i N) fam.I)
    (hPrice:∀ᶠ i in atTop,∀ᶠ N in atTop,∀y∈fam.I,
      0≤prefix i N y-y ∧ prefix i N y-y≤C)
    (hRestrict:∀ᶠ i in atTop,∀ᶠ N in atTop,∀x∈fam.I,∀y∈fam.I,
      prefix i N y=x →
      (fam.tr x).β ((i+1)*(l*K)) N=(fam.tr y).β (i*(l*K)) (N+K)):
    TrialShift.Narrow fam l K C:=by
  filter_upwards [hCont,hPrice,hRestrict] with i a b c
  filter_upwards [a,b,c] with N hC hP hR
  intro x hx
  have hxI:x∈fam.I:=⟨by linarith [hx.1],hx.2.trans width⟩
  have hSub:Icc (x-C) x⊆fam.I:=fun y hy=>⟨by linarith [hx.1,hy.1],hy.2.trans hxI.2⟩
  obtain ⟨y,hy,he⟩:=actual_prefix_displacement_match x C (prefix i N) hc.le (hC.mono hSub)
    (fun y hy=>hP y (hSub hy))
  exact ⟨y,hy,hR x hxI y (hSub hy) he⟩

end B7ActualOldVacuumShift
