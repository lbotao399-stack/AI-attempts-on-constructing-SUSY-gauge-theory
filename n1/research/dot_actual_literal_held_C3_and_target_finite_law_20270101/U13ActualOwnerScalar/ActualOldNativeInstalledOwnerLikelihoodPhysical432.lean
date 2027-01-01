import ActualOldNativeInstalledOwnerLikelihood432
import ActualOldNativeScheduledCoarseBoxAbsoluteLocalLikelihood432
/-! The original scalar owner law on the SAME actual raw Q, registered
ordinary input, chosen sectors, and moving physical U/tag tuple.
The energy/log/profile/frozen banks are original supplied physical
arrays, not alternative likelihoods. The retained actual H1 factor
is obtained from nonzero of precisely this owner B. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
 XuGap.ActualOldReverseRawTaggedPredictor432 XuGap.NativeSchwartz
 XuGap.ActualSixPhysicalRows851 XuGap.ActualInnerOwnerRefinement851
open scoped BigOperators
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
variable (S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
variable (v:ActualPhysicalRowScalars)(U Ubar:Config N.val)(W Q:Config M.val)(cut:ℕ)
variable (Sf:Finset (RegisteredFace N.val))(Sn:Finset (RegisteredBond M.val))
variable {Flag:Type}[Fintype Flag][DecidableEq Flag]
variable (flag:Flag→NativeSite M.val)(Bad:Finset Flag)(r:ℝ)
variable {Patch Order TagA TagB Box Edge Face:Type}
 [Fintype Patch][Fintype Order][Nonempty Order][Fintype TagA][Nonempty TagA]
 [Fintype TagB][Nonempty TagB][Fintype Box][Nonempty Box][Fintype Edge][Fintype Face]
variable {JN:ℕ}
variable (Geo:RawPredictorGeometry (n:=N.val) (m:=M.val) (Patch:=Patch) (Order:=Order)
    (TagA:=TagA) (TagB:=TagB) (Box:=Box) (Edge:=Edge) (Face:=Face) JN)
variable (a:Site M.val→TagA)(b:Link M.val→TagB)
variable {A H Fr De Pr:Type}[Fintype A][Fintype H][Fintype De][Fintype Pr]
variable (o:originalFullSeedComponent851 (generatedSeedSites (registeredOrdinaryInput S step row v U Ubar W Q cut) step.L flag Sf Sn Bad) r)
variable (fine:H→RegisteredFace N.val→NativeSite M.val)(noise:H→RegisteredBond M.val→NativeSite M.val)
variable (coarse:H→RegisteredFace M.val→NativeSite M.val)(compl:H→RegisteredComplement M.val→NativeSite M.val)
variable (affine:H→A→NativeSite M.val)
variable (D:H→Rows (RegisteredFace N.val) (RegisteredBond M.val) (RegisteredFace M.val) (RegisteredComplement M.val))
variable (w:H→ℝ)(selected:H→A→Bool)(cur mean:H→A→ℝ)(β:ℂ)
variable (frozen:Finset Fr)(fsite:Fr→NativeSite M.val)(sg:ℂ)
variable (anchorsDe:De→Finset (NativeSite M.val))(anchorsPr:Pr→Finset (NativeSite M.val))
variable (kindPr:Pr→OriginalShortMandatoryKind851)(detLog:De→ℂ)(profile:Pr→ℂ)
def actualOldNativePhysicalInstalledOwnerFactor432:ℂ:=
  actualOldNativeInstalledOwnerFactor432
    (generatedSeedSites (registeredOrdinaryInput S step row v U Ubar W Q cut) step.L flag Sf Sn Bad) r o
    fine noise coarse compl affine D w selected cur mean β frozen fsite sg anchorsDe
    actualOldNativeReverseLikelihoodAnchors432 anchorsPr kindPr detLog
    (actualOldNativeRawReverseLikelihoodKey432 Geo U a b) profile

/-- The exact target hLik argument of packet43, with the same selected
physical owner B. No independent product-nonzero assumption. -/
theorem actualOldNativePhysicalInstalledOwnerLikelihoodNonzero432
    (hB:actualOldNativePhysicalInstalledOwnerFactor432 S step row v U Ubar W Q cut Sf Sn flag Bad r Geo a b o
      fine noise coarse compl affine D w selected cur mean β frozen fsite sg anchorsDe anchorsPr kindPr detLog profile≠0):
    (∏l∈actualOldNativeGeneratedLikelihoodRows432
      (generatedSeedSites (registeredOrdinaryInput S step row v U Ubar W Q cut) step.L flag Sf Sn Bad) r o,
      (actualOldNativeRawReverseLikelihoodKey432 Geo U a b l:ℂ))≠0:=by
  exact actualOldNativeInstalledOwnerLikelihoodNonzero432 _ r o fine noise coarse compl affine D w selected cur mean β
    frozen fsite sg anchorsDe actualOldNativeReverseLikelihoodAnchors432 anchorsPr kindPr detLog
    (actualOldNativeRawReverseLikelihoodKey432 Geo U a b) profile hB
/-- Same original reverse local owner scalar selected weight, with
literal actual owner product and other original factors. -/
def actualOldNativePhysicalInstalledScalar432
    {γ:Type}[Fintype γ]
    (O:Finset (originalFullSeedComponent851 (generatedSeedSites (registeredOrdinaryInput S step row v U Ubar W Q cut) step.L flag Sf Sn Bad) r))
    (ratio:γ→ℂ)(base score:ℂ):ℂ:=
  ((∏owner∈O,actualOldNativePhysicalInstalledOwnerFactor432 S step row v U Ubar W Q cut Sf Sn flag Bad r Geo a b owner
      fine noise coarse compl affine D w selected cur mean β frozen fsite sg anchorsDe anchorsPr kindPr detLog profile)*
    (∏g,ratio g))*base*score

theorem actualOldNativePhysicalInstalledScalarLikelihoodNonzero432
    {γ:Type}[Fintype γ]
    (O:Finset (originalFullSeedComponent851 (generatedSeedSites (registeredOrdinaryInput S step row v U Ubar W Q cut) step.L flag Sf Sn Bad) r))
    (ratio:γ→ℂ)(base score:ℂ)(ho:o∈O)
    (hB:‖actualOldNativePhysicalInstalledScalar432 S step row v U Ubar W Q cut Sf Sn flag Bad r Geo a b
      fine noise coarse compl affine D w selected cur mean β frozen fsite sg anchorsDe anchorsPr kindPr detLog profile O ratio base score‖≠0):
    (∏l∈actualOldNativeGeneratedLikelihoodRows432
      (generatedSeedSites (registeredOrdinaryInput S step row v U Ubar W Q cut) step.L flag Sf Sn Bad) r o,
      (actualOldNativeRawReverseLikelihoodKey432 Geo U a b l:ℂ))≠0:=by
  apply actualOldNativePhysicalInstalledOwnerLikelihoodNonzero432 S step row v U Ubar W Q cut Sf Sn flag Bad r Geo a b o
    fine noise coarse compl affine D w selected cur mean β frozen fsite sg anchorsDe anchorsPr kindPr detLog profile
  intro hz
  apply hB
  unfold actualOldNativePhysicalInstalledScalar432
  rw [Finset.prod_eq_zero ho hz]
  simp

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativePhysicalInstalledOwnerLikelihoodNonzero432

#print axioms Step17Source.Occupied.Marked.actualOldNativePhysicalInstalledScalarLikelihoodNonzero432
