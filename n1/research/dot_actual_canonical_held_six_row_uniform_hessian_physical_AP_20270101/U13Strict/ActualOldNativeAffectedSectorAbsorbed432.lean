import ActualOldNativeAffectedComponentAbsorption432

/-! Exact p118 component-local bounded affected count absorption in a
nonzero original (10.10) sector. The exact 20r assigned component,
canonical rough mask and actual physical large fine/noise price all
belong to the same registered X. Only the numerical scale smallness
and bounded-cost coefficient remain; no owner/count callback. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualNativeFaceSelectorBall851 XuGap.ActualPhysicalRowPriceBinding851
  XuGap.ActualNativeCurvatureChord851 XuGap.ActualInnerOwnerRefinement851 XuGap.ActualChosenSeedSector851
open scoped BigOperators
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
variable (S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
variable (v:ActualPhysicalRowScalars)(U Ubar:Config N.val)(W Q:Config M.val)(cut:ℕ)
variable (Sf:Finset (RegisteredFace N.val))(Sn:Finset (RegisteredBond M.val))
variable (χ:ℝ→ℝ)(aF aN:ℝ)
variable {Flag:Type}[Fintype Flag][DecidableEq Flag]
variable (flag:Flag→NativeSite M.val)(Bad:Finset Flag)(r:ℝ)
variable (A:ActualInnerComponent (generatedSeedSites (registeredOrdinaryInput S step row v U Ubar W Q cut) step.L flag Sf Sn Bad) r)

theorem actualOldNativeAffectedSectorAbsorbed432(ρ T t C ε:ℝ)
    (hr:0≤r)(hρ:ρ≤r)(haF:0<aF)(haN:0<aN)(hTF:2*aF≤T)(hTN:2*aN≤T)
    (hχ:∀z,4≤z→χ z=0)
    (h:actualOldNativeOriginalSectorProduct432 S step row v U Ubar W Q cut Sf Sn χ aF aN≠0)
    (ht:0≤t)(hT:0<T)(htT:t≤T)(hC:0≤C)(hε:0≤ε)
    (hSmall:24*C*((2*⌊ρ⌋₊+1:ℕ):ℝ)^4*(t/T)≤ε):
    let assigned:=actualOldNativeInnerAssignedFaces432 S step row v U Ubar W Q cut flag Sf Sn Bad r A
    let fineComponent:=actualOldNativeInnerFineComponent432 S step row v U Ubar W Q cut flag Sf Sn Bad r A
    let noiseComponent:=actualOldNativeInnerNoiseComponent432 S step row v U Ubar W Q cut flag Sf Sn Bad r A
    let rough:=assigned\actualOldNativeCanonicalWeakFaceRoster432 S step row v U Ubar W Q cut ρ T
    let largeFine:=fineComponent∩actualOldNativeVeryLargeFine432 S step row v U Ubar W Q cut T
    let largeNoise:=noiseComponent∩actualOldNativeVeryLargeNoise432 S step row v U Ubar W Q cut T
    C*t^2*(rough.card:ℝ)≤ε*(
      (∑p∈largeFine,t*chord ((registeredOrdinaryInput S step row v U Ubar W Q cut).fineGroup p))+
      ∑p∈largeNoise,chord ((registeredOrdinaryInput S step row v U Ubar W Q cut).noiseGroup p)^2):=by
  classical
  intro assigned fineComponent noiseComponent rough largeFine largeNoise
  have hCount:=actualOldNativeAffectedInnerOwnerFromSector432 S step row v U Ubar W Q cut Sf Sn χ aF aN
    flag Bad r A ρ T hr hρ haF haN hTF hTN hχ h
  have hAbs:=actualOldNativeAffectedCountAbsorptionScalar432 largeFine.card largeNoise.card rough.card
    ρ t T C ε ht hT htT hC hε hCount hSmall
  exact hAbs.trans (mul_le_mul_of_nonneg_left
    (actualOldNativeVeryLargeEnergyLower432 S step row v U Ubar W Q cut fineComponent noiseComponent T t ht hT.le) hε)

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeAffectedSectorAbsorbed432
