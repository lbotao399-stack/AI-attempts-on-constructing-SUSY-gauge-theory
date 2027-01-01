import ActualOldNativeAllChannelRawActionBound432
import ActualOldNativeRawProfileBound432
import ActualOldNativeRawLikelihoodBound432
import ActualOldNativeCanonicalRawBareBorel432
import ActualOldNativeCanonicalRawBareCore432
import ActualOldNativeAllChannelRawActionBorel432
import ActualOldNativeRawProfilesBorel432
import ActualOldNativeRawReverseLikelihoodKeyLaw432
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualChosenSeedSector851 XuGap.ActualPhysicalRowPriceBinding851
  XuGap.ActualReplicaPlaquette851 XuGap.ActualNativeFaceSelectorBall851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualRepairCompatiblePair851
  XuGap.ActualFrameCompletedProjector851 XuGap.ActualOldReverseRawTaggedPredictor432
open XuGap.ActualChosenSeedSector851 XuGap.ActualRepairCompactAngle851 XuGap.ActualNativeCurvatureChord851
open Matrix MeasureTheory XuGap.Sprint19 XuGap.ActualSelectedGramWindowBinding851 XuGap.ActualNativeInverseShell851 XuGap.ActualNativePathJetPrice851 XuGap.ActualNativeCanonicalLiftPath851
open XuGap.ActualGeneratedAffineMask851 XuGap.ActualEnergyOccurrence851 XuGap.ActualSixPhysicalRows851 XuGap.NativeSchwartz XuGap.ActualInnerOwnerRefinement851
open scoped BigOperators Matrix
noncomputable section
set_option maxHeartbeats 3000000
set_option quotPrecheck false
set_option maxRecDepth 4096
variable {N M:ℕ+}
local instance b1OwnerHeldN34W942BareCoreThin5 : NeZero N.val:=⟨N.ne_zero⟩
local instance b1OwnerHeldM34W942BareCoreThin5 : NeZero M.val:=⟨M.ne_zero⟩
local instance b1OwnerHeldMetric34W942BareCoreThin5 : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local notation "H"=>ActualOldNativeAffineChannel432
local notation "idH"=>actualOldNativeAffineIdentityChannel432
local notation "PS"=>XuGap.ActualFiniteSU2OverlapU01.Site
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
variable (T:H→ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=I))(V:Config M.val)
variable {TagA TagB:Type}[Fintype TagA][Nonempty TagA][DecidableEq TagA][Fintype TagB][Nonempty TagB]
local instance b1OwnerHeldNonempty34W942BareCoreThin5 : Nonempty (Fin 4→Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩
variable (axialDecode:PS M.val→TagA→I×FrameOrder)
variable (member:Link M.val→TagB→I)(decode:Link M.val→(Fin step.J→Fin 4→Fin step.L)→TagB)
variable (δF δQ Cn:ℝ)(a:PS M.val→TagA)(β:Link M.val→TagB)(hδQ:δQ≤1)
local notation "G"=>actualOldNativeRawSharedSiteGeometry432 (hNM:=hNM) (T idH) axialDecode member decode δF δQ Cn
local notation "Ubar"=>centeredReplica (n:=N.val) step.L V
local notation "Qbar"=>rawPredictor432 G Ubar a β hδQ
variable (steps:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)(v:ActualPhysicalRowScalars)(cut:ℕ)
local notation "S"=>actualOldDiagonalHistory432 steps
local notation "Xbar"=>registeredOrdinaryInput S step row v Ubar Ubar V Qbar cut
variable (Sf:Finset (RegisteredFace N.val))(Sn:Finset (RegisteredBond M.val))
variable {Seed:Type}[Fintype Seed]
variable (sites0:Seed→Finset (NativeSite M.val))(tag:PS M.val→FrameOrder)(r:ℝ)
local notation "tree"=>actualOldNativeRawLocalTreeMask432 step.L step.hL hNM tag
local notation "w"=>fun (_:H)=>(1/384:ℝ)
variable (χ rho:ℝ→ℝ)(δ Wth cchart:ℝ)
variable {Klabel:Type}(selectedK:Finset Klabel)(Xsupport:Klabel→Finset (PS N.val))
local notation "covered"=>actualOldNativeInputCovered432 selectedK Xsupport
local notation "active"=>actualActiveLink sites0 step.L r tree
local notation "PrTy"=>ActualOldNativeOwnerProfileKey432 (RegisteredFace N.val) (RegisteredBond M.val) N.val
local notation "LIK"=>ActualOldNativeReverseLikelihoodKey432 M.val
local notation "Xraw"=> (fun U:Config N.val=>registeredOrdinaryInput S step row v U Ubar V (rawPredictor432 G U a β hδQ) cut)
local notation "Draw"=> (fun U:Config N.val=>actualOldNativeAllChannelMovingEnergy432 (hNM:=hNM) T V axialDecode member decode
  δF δQ Cn a β hδQ steps row v cut U)
local notation "angleRaw"=> (fun U:Config N.val=>fun e:Link N.val=>angle (U e*(Ubar e)⁻¹))
local notation "preprofileRaw"=> (fun U:Config N.val=>actualOldNativeOwnerPreHaarProfileValue432 (Xraw U) χ rho δ Wth cchart Sf Sn covered
  (actualOldNativeFineBad432 U v.t) active (angleRaw U))
local notation "bare"=>actualOldNativeCanonicalRawBareSource432 (hNM:=hNM) T V axialDecode member decode δF δQ Cn a β hδQ
  steps row v cut Sf Sn sites0 tag r χ rho δ Wth cchart selectedK Xsupport


/-- Fixed finite physical bare integrand is bounded. This pays the
actual frozen/active Fubini integrability with no uniform lattice
estimate and no differentiability of branch selection. -/
theorem actualOldNativeCanonicalRawBareBound432
    (hχ:∀t,0≤χ t∧χ t≤1)(hρ:∀t,0≤rho t∧rho t≤1)(βc:ℂ):
    actualFiniteBounded432 (fun U:Config N.val=>bare U βc):=by
  unfold actualOldNativeCanonicalRawBareSource432
  apply actualFiniteBoundedMul432
  · apply actualFiniteBoundedMul432
    · obtain ⟨C,hC,h⟩:=actualOldNativeAllChannelRawActionBound432 (hNM:=hNM) T V axialDecode member decode
        δF δQ Cn a β hδQ steps row v cut w
      refine ⟨Real.exp (‖βc‖*C),(Real.exp_pos _).le,fun U=>?_⟩
      rw [Complex.norm_exp]
      apply Real.exp_le_exp.mpr
      exact (Complex.re_le_norm _).trans
        ((norm_mul_le _ _).trans (by simpa using mul_le_mul_of_nonneg_left (h U) (norm_nonneg βc)))
    · apply actualFiniteBoundedProd432
      intro l
      refine ⟨max (Fintype.card TagA:ℝ) (Fintype.card TagB:ℝ),by positivity,fun U=>?_⟩
      unfold actualOldNativeRawReverseLikelihoodKey432
      have h:=actualOldNativeRawReverseLikelihoodBound432 G U a β
        (fromNativeSite l.1,l.2)
      simpa [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg h.1] using h.2
  · apply actualFiniteBoundedProd432
    intro l
    exact ⟨1,zero_le_one,fun U=>actualOldNativeRawPreHaarProfileBound432 (Xraw U) χ rho δ Wth cchart Sf Sn
      covered (actualOldNativeFineBad432 U v.t) active (angleRaw U) hχ hρ l⟩

theorem actualOldNativeCanonicalRawBareIntegrable432
    (hF:0≤δF)(hFsmall:δF≤actualOldNativeRawBorelUniformThreshold432)
    (hχ:Measurable χ)(hρ:Measurable rho)
    (hχb:∀t,0≤χ t∧χ t≤1)(hρb:∀t,0≤rho t∧rho t≤1)(βc:ℂ)
    (μ:Measure (Config N.val))[IsFiniteMeasure μ]:
    Integrable (fun U:Config N.val=>bare U βc) μ:=by
  exact actualFiniteBoundedIntegrable432 μ _
    (actualOldNativeCanonicalRawBareUniformBorel432 (hNM:=hNM) T V axialDecode member decode δF δQ Cn
      a β hδQ steps row v cut Sf Sn sites0 tag r χ rho δ Wth cchart selectedK Xsupport hF hFsmall hχ hρ βc)
    (actualOldNativeCanonicalRawBareBound432 (hNM:=hNM) T V axialDecode member decode δF δQ Cn
      a β hδQ steps row v cut Sf Sn sites0 tag r χ rho δ Wth cchart selectedK Xsupport hχb hρb βc)
theorem actualOldNativeCanonicalRawBareRealNonneg432
    (hχ:∀t,0≤χ t∧χ t≤1)(hρ:∀t,0≤rho t∧rho t≤1)(βr:ℝ)(U:Config N.val):
    ∃r:ℝ,0≤r∧bare U (βr:ℂ)=(r:ℂ):=by
  classical
  have hPr(l:PrTy):∃r:ℝ,0≤r∧preprofileRaw U l=(r:ℂ):=
    actualOldNativeRawPreHaarProfileRealNonneg432 (Xraw U) χ rho δ Wth cchart Sf Sn
      covered (actualOldNativeFineBad432 U v.t) active (angleRaw U) hχ hρ l
  choose f hf hfEq using hPr
  have hLik(l:LIK):0≤actualOldNativeRawReverseLikelihoodKey432 G U a β l:=
    (actualOldNativeRawReverseLikelihoodBound432 G U a β (fromNativeSite l.1,l.2)).1
  let R:=Real.exp (-βr*actualOldNativeMandatoryRawAction432 (Draw U) w)*
    (∏l:LIK,actualOldNativeRawReverseLikelihoodKey432 G U a β l)*(∏l:PrTy,f l)
  refine ⟨R,mul_nonneg (mul_nonneg (Real.exp_pos _).le (Finset.prod_nonneg fun l _=>hLik l))
    (Finset.prod_nonneg fun l _=>hf l),?_⟩
  unfold actualOldNativeCanonicalRawBareSource432 R
  simp_rw [hfEq]
  push_cast
  rfl

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeCanonicalRawBareBound432
#print axioms Step17Source.Occupied.Marked.actualOldNativeCanonicalRawBareIntegrable432

#print axioms Step17Source.Occupied.Marked.actualOldNativeCanonicalRawBareRealNonneg432
