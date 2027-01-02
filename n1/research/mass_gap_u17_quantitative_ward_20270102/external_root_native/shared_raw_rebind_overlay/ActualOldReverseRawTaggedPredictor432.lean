import ActualOldNativeRawTaggedPredictorCore432
import ActualOldReverseLikelihoodOwnerRoster432

/-! Rebind staging ONLY. The 24 shared declarations from
RawPredictorGeometry to rawPredictor432 are exactly the native
core (verified modulo whitespace). The original historical
rawReverseLikelihood432 wrapper is preserved byte-for-byte.
Do not coimport the old duplicate raw predictor declarations. -/
namespace XuGap.ActualOldReverseRawTaggedPredictor432
open ActualFiniteSU2OverlapU01 ActualU1GaugeAdmissionU01
  ActualNativeCurvatureChord851 ActualNativeSignedRootedPredictor851
  ActualNativeSignedPathStokes948 ActualFrameRowMinimizer851
  ActualPredictorTrueMean851
open scoped BigOperators InnerProductSpace
noncomputable section
variable {n m:ℕ}[NeZero n][NeZero m]
variable {Patch Order TagA TagB Box Edge Face:Type*}
 [Fintype Patch][Fintype Order][Nonempty Order][Fintype TagA][Nonempty TagA]
 [Fintype TagB][Nonempty TagB][Fintype Box][Nonempty Box][Fintype Edge][Fintype Face]

variable {JN:ℕ}
variable (G:RawPredictorGeometry (n:=n)(m:=m)(Patch:=Patch)(Order:=Order)
  (TagA:=TagA)(TagB:=TagB)(Box:=Box)(Edge:=Edge)(Face:=Face) JN)

/-- Actual likelihood and Q have exactly the SAME site tests,
eligible sets, connector-average test and centered box decoder.
Unit is merely held geometry/state, not a forward probability
after raw U becomes a function of Used. -/
def rawReverseLikelihood432(U:Config n)(a:Site m→TagA)(b:Link m→TagB)
    (key:ActualOldReverseLikelihoodKey432 m):ℝ:=
  actualOldReverseLikelihoodValue432 JN
    (fun (_:Unit)=>rawSiteOK432 G) (fun (_:Unit)=>rawSiteEligible432 G)
    (fun (_:Unit)=>rawBondOK432 G) G.decode () U a b key

end
end XuGap.ActualOldReverseRawTaggedPredictor432
