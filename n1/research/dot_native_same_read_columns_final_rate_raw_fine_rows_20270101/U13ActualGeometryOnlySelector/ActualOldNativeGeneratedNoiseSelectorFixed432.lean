import ActualOldNativeAllChannelGeneratedSelectors432
/-! Exact generated noise read roster and selector independent of
numeric chosen frame read, as only original root/lift/axis appear. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualGeneratedAffineMask851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualPhysicalFlatSymbolEntry851
open scoped BigOperators
noncomputable section
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local notation "H"=>ActualOldNativeAffineChannel432
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
variable (T:H→ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=I))(V V':Config M.val)
variable {Seed:Type}[Fintype Seed]
variable (sites:Seed→Finset (NativeSite M.val))(r:ℝ)(tree:Link N.val→Bool)
theorem actualOldNativeAffineNoisePotentialFixed432(h:H)(e:Link M.val):
    actualOldNativeAffinePhysicalNoisePotential432 (hNM:=hNM) T V h e=
      actualOldNativeAffinePhysicalNoisePotential432 (hNM:=hNM) T V' h e:=by
  unfold actualOldNativeAffinePhysicalNoisePotential432 actualOldNativeAffineChosenBond432 actualOldNativeAffineChosenTable432
    actualFirstSharedSiteBondRecord432 actualOldNativeSameBorelSharedTable432
  rfl

theorem actualOldNativeAffineSelectNoiseFixed432(h:H)(e:Link M.val):
    actualOldNativeAffineSelectNoise432 (hNM:=hNM) T V sites r tree h e=
      actualOldNativeAffineSelectNoise432 (hNM:=hNM) T V' sites r tree h e:=by
  unfold actualOldNativeAffineSelectNoise432
  have he:actualOldNativeAffinePhysicalNoisePotential432 (hNM:=hNM) T V h=
      actualOldNativeAffinePhysicalNoisePotential432 (hNM:=hNM) T V' h:=
    funext (actualOldNativeAffineNoisePotentialFixed432 (hNM:=hNM) T V V' h)
  rw [he]
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeAffineNoisePotentialFixed432
#print axioms Step17Source.Occupied.Marked.actualOldNativeAffineSelectNoiseFixed432
