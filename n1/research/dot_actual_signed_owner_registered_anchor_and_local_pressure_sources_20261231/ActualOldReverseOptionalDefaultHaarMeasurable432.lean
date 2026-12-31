import ActualOldReverseFrozenJointMandatoryMeasurable432
import B7ActualOldOptionalDefaultOutsideB432
import B7ActualOldOneUsedOptionalHaar432

/-! Literal original current optional default and Haar exponent Borel.
Keep optional structural key and one numerical scalar in Weight.
No differentiation of actual hard guard or extra density. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open XuGap XuGap.Sprint19 ActualFiniteSU2OverlapU01 ActualGeneratedComponentIntegrated851
  ActualGeneratedMandatorySplit851 ActualGeneratedSeedGeometry851 ActualPhysicalRowPriceBinding851
open Step17Source.Occupied.HardTwo
open MeasureTheory Set
variable {N M:ℕ+}{Seed Z:Type}[Fintype Seed][MeasurableSpace Z]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local notation "H"=>ActualFirstSignedChannel432
local notation "F"=>RegisteredFace N.val
local notation "B"=>RegisteredBond M.val
local notation "C"=>RegisteredFace M.val
local notation "K"=>RegisteredComplement M.val
local notation "Pr"=>ActualOldOwnerProfileKey432 F B N.val
variable (OG:ActualOwnerGeometry (Y:=NativeSite M.val)(Seed:=Seed)(F:=F)(B:=B)(C:=C)(K:=K)
  (A:=InputRow F B)(H:=H)(Fr:=Link N.val)(De:=Link N.val)
  (Tag:=ActualOldReverseLikelihoodKey432 M.val)(Pr:=Pr))
variable (OV:ActualOwnerValues (Z:=Z)(F:=F)(B:=B)(C:=C)(K:=K)
  (A:=InputRow F B)(H:=H)(De:=Link N.val)
  (Tag:=ActualOldReverseLikelihoodKey432 M.val)(Pr:=Pr))

theorem actualOldOptionalDefaultValueMeasurable432
    (hard:Pr→Z→ℝ)(k:actualOldOptionalDefaultRoster432 OG)
    (hp:Measurable (fun z=>OV.profile z k.val))
    (hh:Measurable (hard k.val)):
    Measurable (actualOldOptionalDefaultValue432 OG OV hard k):=by
  unfold actualOldOptionalDefaultValue432
  split
  · exact measurable_const.mul (hp.sub measurable_const)
  · exact (Complex.continuous_ofReal.measurable.comp hh).mul (hp.sub measurable_const)

/-- One actual regular Haar optional physical exponent after
its protector and before its original grade/Mayer construction. -/
def actualOldOptionalHaarProtectedExponentValue432
    (outer radius:Z→ℝ)(z:Z):ℂ:=
  if outer z=0 then 0 else
    (outer z:ℂ)*(Real.log (actualOldOwnerHaarSincRatio432 (radius z)):ℂ)

theorem actualOldOptionalHaarProtectedExponentMeasurable432
    (outer radius:Z→ℝ)(ho:Measurable outer)(hr:Measurable radius):
    Measurable (actualOldOptionalHaarProtectedExponentValue432 outer radius):=by
  unfold actualOldOptionalHaarProtectedExponentValue432
  exact Measurable.ite (measurableSet_eq ho measurable_const) measurable_const
    ((Complex.continuous_ofReal.measurable.comp ho).mul
      (Complex.continuous_ofReal.measurable.comp (Real.measurable_log.comp
        (actualOldOwnerHaarSincRatioMeasurable432.comp hr))))

/-- Output radius is literal same actual held completion;
not an independent possible coordinate or diagonal approximation. -/
theorem actualOldOneUsedHaarExponentValueEq432
    {I:Type}[Fintype I][DecidableEq I]
    (A:ActualOrdinaryHeldPhysicalCoordinates N I (ActualOldAllChannelInputRow432 N M))
    (L:ℕ)(sites:Seed→Finset (NativeSite M.val))(r:ℝ)(tree:Link N.val→Bool)
    (outer:Link N.val→(A.used→ℝ)→ℝ)
    (e:actualOldOptionalHaarRoster432 (N:=N)(M:=M) L sites r tree)
    (z:A.used→ℝ):
    actualOldOneUsedOptionalHaarExponent432 A L sites r tree outer e z=
      actualOldOptionalHaarProtectedExponentValue432 (outer e.val)
        (fun z=>actualOldReverseHeldPhysicalLinkRadius432 A z e.val) z:=rfl

end Step17Source.Occupied.Marked
