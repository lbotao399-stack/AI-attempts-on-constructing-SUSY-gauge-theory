import ActualOldNativeAffectedInnerOwner432

/-! Original (10.10) sector profile product over every physical
fine plaquette and noise bond. A nonzero chosen sector product
supplies the exact formerly explicit unchosen-small constraints,
with no pointwise extra hypotheses. Bad output flags belong to
the same typed seed roster but do not change these two factors. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualNativeFaceSelectorBall851 XuGap.ActualPhysicalRowPriceBinding851
  XuGap.ActualNativeCurvatureChord851 XuGap.ActualU1GaugeAdmissionU01
  XuGap.ActualInnerOwnerRefinement851 XuGap.ActualChosenSeedSector851
open scoped BigOperators
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
variable (S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
variable (v:ActualPhysicalRowScalars)(U Ubar:Config N.val)(W Q:Config M.val)(cut:ℕ)
variable (Sf:Finset (RegisteredFace N.val))(Sn:Finset (RegisteredBond M.val))
variable (χ:ℝ→ℝ)(aF aN:ℝ)

def actualOldNativeFineSectorFactor432(p:RegisteredFace N.val):ℝ:=by
  classical
  let a:=χ ((chord ((registeredOrdinaryInput S step row v U Ubar W Q cut).fineGroup p)/aF)^2)
  exact if p∈Sf then 1-a else a

def actualOldNativeNoiseSectorFactor432(p:RegisteredBond M.val):ℝ:=by
  classical
  let a:=χ ((chord ((registeredOrdinaryInput S step row v U Ubar W Q cut).noiseGroup p)/aN)^2)
  exact if p∈Sn then 1-a else a

def actualOldNativeOriginalSectorProduct432:ℝ:=
  (∏p:RegisteredFace N.val,actualOldNativeFineSectorFactor432 S step row v U Ubar W Q cut Sf χ aF p)*
  (∏p:RegisteredBond M.val,actualOldNativeNoiseSectorFactor432 S step row v U Ubar W Q cut Sn χ aN p)

theorem actualOldNativeOriginalSectorSmallFactors432
    (h:actualOldNativeOriginalSectorProduct432 S step row v U Ubar W Q cut Sf Sn χ aF aN≠0):
    (∀p:RegisteredFace N.val,p∉Sf→χ ((chord ((registeredOrdinaryInput S step row v U Ubar W Q cut).fineGroup p)/aF)^2)≠0) ∧
    (∀p:RegisteredBond M.val,p∉Sn→χ ((chord ((registeredOrdinaryInput S step row v U Ubar W Q cut).noiseGroup p)/aN)^2)≠0):=by
  classical
  constructor
  · intro p hp hz
    apply h
    unfold actualOldNativeOriginalSectorProduct432
    have hzero:actualOldNativeFineSectorFactor432 S step row v U Ubar W Q cut Sf χ aF p=0:=by
      simp [actualOldNativeFineSectorFactor432,hp,hz]
    rw [Finset.prod_eq_zero (Finset.mem_univ p) hzero,zero_mul]
  · intro p hp hz
    apply h
    unfold actualOldNativeOriginalSectorProduct432
    have hzero:actualOldNativeNoiseSectorFactor432 S step row v U Ubar W Q cut Sn χ aN p=0:=by
      simp [actualOldNativeNoiseSectorFactor432,hp,hz]
    rw [Finset.prod_eq_zero (Finset.mem_univ p) hzero,mul_zero]

variable {Flag:Type}[Fintype Flag][DecidableEq Flag]
variable (flag:Flag→NativeSite M.val)(Bad:Finset Flag)(r:ℝ)
variable (A:ActualInnerComponent (generatedSeedSites (registeredOrdinaryInput S step row v U Ubar W Q cut) step.L flag Sf Sn Bad) r)

theorem actualOldNativeAffectedInnerOwnerFromSector432(ρ T:ℝ)
    (hr:0≤r)(hρ:ρ≤r)(haF:0<aF)(haN:0<aN)(hTF:2*aF≤T)(hTN:2*aN≤T)
    (hχ:∀z,4≤z→χ z=0)
    (h:actualOldNativeOriginalSectorProduct432 S step row v U Ubar W Q cut Sf Sn χ aF aN≠0):
    let assigned:=actualOldNativeInnerAssignedFaces432 S step row v U Ubar W Q cut flag Sf Sn Bad r A
    let fineComponent:=actualOldNativeInnerFineComponent432 S step row v U Ubar W Q cut flag Sf Sn Bad r A
    let noiseComponent:=actualOldNativeInnerNoiseComponent432 S step row v U Ubar W Q cut flag Sf Sn Bad r A
    (assigned\actualOldNativeCanonicalWeakFaceRoster432 S step row v U Ubar W Q cut ρ T).card≤
      24*(2*⌊ρ⌋₊+1)^4*(fineComponent∩actualOldNativeVeryLargeFine432 S step row v U Ubar W Q cut T).card+
      12*(2*⌊ρ⌋₊+1)^4*(noiseComponent∩actualOldNativeVeryLargeNoise432 S step row v U Ubar W Q cut T).card:=by
  obtain ⟨hF,hN⟩:=actualOldNativeOriginalSectorSmallFactors432 S step row v U Ubar W Q cut Sf Sn χ aF aN h
  exact actualOldNativeAffectedInnerOwnerCount432 S step row v U Ubar W Q cut flag Sf Sn Bad r A
    ρ T aF aN χ hr hρ haF haN hTF hTN hχ hF hN
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeOriginalSectorSmallFactors432
#print axioms Step17Source.Occupied.Marked.actualOldNativeAffectedInnerOwnerFromSector432
