import ActualOldNativePhysicalTagRegistration432
import ActualOldReverseLikelihoodOwnerRoster432
import OriginalActualFrameMinimumExistence851
import OriginalActualPredictorTrueMean851
import OriginalActualNativeSignedPathStokes948

/-! Literal original §7.1 moving raw tagged predictor.
The same actual finite ordered patch/axial frame geometry,
centered J-fold box decoder and shared physical site/bond tags
generate BOTH actual Q(U) and the corresponding H1 likelihood.
On successful site branch choose the rooted global minimizer
(original strict uniqueness supplier), on failure actual tagged
axial frame; on successful bond branch normalized true connector
average, on failure actual tagged connector. Zero likelihood
does not normalize or resample a tag. Actual patch/read/source
registration, eligibility existence and strict analytic branch
uniqueness/measurability are still physical receipts. Source-only. -/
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

/-- Actual finite lifted geometry, with original distinct
order/axial/sample labels and true native physical evaluations.
The caller supplies the original PATCH/route/decode registers,
not an arbitrary connector value. -/
structure RawPredictorGeometry (JN:ℕ) where
  L:ℕ
  site:Site m→Patch→Site n
  root:Site m→Patch
  pairPath:Site m→Patch→Patch→Order→List Step
  rootPath:Site m→Patch→Order→List Step
  axialRoot:Site m→TagA→Site n
  axialPath:Site m→TagA→Patch→List Step
  edgeStart:Site m→Edge→Patch
  edgeEnd:Site m→Edge→Patch
  edgeAxis:Site m→Edge→Fin 4
  face:Site m→Face→Site n×Fin 4×Fin 4
  sampleLeft:Link m→TagB→Patch
  sampleRight:Link m→TagB→Patch
  decode:Link m→(Fin JN→Box)→TagB
  δF:ℝ
  δQ:ℝ
  Cn:ℝ

variable {JN:ℕ}
variable (G:RawPredictorGeometry (n:=n)(m:=m)(Patch:=Patch)(Order:=Order)
  (TagA:=TagA)(TagB:=TagB)(Box:=Box)(Edge:=Edge)(Face:=Face) JN)

def rawPair432(U:Config n)(y:Site m)(i j:Patch)(o:Order):SU2:=
  signedTransport U (G.site y i) (G.pairPath y i j o)

def rawRoot432(U:Config n)(y:Site m)(i:Patch)(o:Order):SU2:=
  signedTransport U (G.site y (G.root y)) (G.rootPath y i o)

def rawSiteOK432(U:Config n)(y:Site m):Prop:=
  ∀i j:Patch,∀o σ:Order,
    chord (rawRoot432 G U y i σ*rawPair432 G U y i j o*
      (rawRoot432 G U y j σ)⁻¹)<G.δF

def rawRootedMin432(U:Config n)(y:Site m):Patch→SU2:=
  Classical.choose (actualRootedMinimumExists (rawPair432 G U y)
    (actualOldUniformReference432 Order) (G.root y))

theorem rawRootedMinRoot432(U:Config n)(y:Site m):
    rawRootedMin432 G U y (G.root y)=1:=
  (Classical.choose_spec (actualRootedMinimumExists (rawPair432 G U y)
    (actualOldUniformReference432 Order) (G.root y))).1

theorem rawRootedMinCost432(U:Config n)(y:Site m)(h:Patch→SU2):
    totalCost (rawPair432 G U y) (actualOldUniformReference432 Order) (rawRootedMin432 G U y)≤
      totalCost (rawPair432 G U y) (actualOldUniformReference432 Order) h:=
  (Classical.choose_spec (actualRootedMinimumExists (rawPair432 G U y)
    (actualOldUniformReference432 Order) (G.root y))).2 h

def rawAxial432(U:Config n)(y:Site m)(a:TagA)(i:Patch):SU2:=
  (signedTransport U (G.axialRoot y a) (G.axialPath y a (G.root y)))⁻¹*
    signedTransport U (G.axialRoot y a) (G.axialPath y a i)

theorem rawAxialRoot432(U:Config n)(y:Site m)(a:TagA):
    rawAxial432 G U y a (G.root y)=1:=by simp [rawAxial432]

def rawSiteEligible432(U:Config n)(y:Site m)(a:TagA):Prop:=
  (∑e:Edge,chord (rawAxial432 G U y a (G.edgeStart y e)*
    U (G.site y (G.edgeStart y e),G.edgeAxis y e)*
      (rawAxial432 G U y a (G.edgeEnd y e))⁻¹))≤
    G.Cn*(∑p:Face,chord (plaquetteGroup U (G.face y p).1 (G.face y p).2.1 (G.face y p).2.2))

def rawSelectedFrame432(U:Config n)(a:Site m→TagA)(y:Site m)(i:Patch):SU2:=by
  classical
  exact if rawSiteOK432 G U y then rawRootedMin432 G U y i else rawAxial432 G U y (a y) i

theorem rawSelectedFrameRoot432(U:Config n)(a:Site m→TagA)(y:Site m):
    rawSelectedFrame432 G U a y (G.root y)=1:=by
  classical
  unfold rawSelectedFrame432
  split
  · exact rawRootedMinRoot432 G U y
  · exact rawAxialRoot432 G U y (a y)

/-- True connector from both endpoint frames using one shared
site tuple and actual length-L native line. The sample indices
are the actual centered physical support at the two endpoints. -/
def rawConnector432(U:Config n)(a:Site m→TagA)(e:Link m)(b:TagB):SU2:=
  rawSelectedFrame432 G U a e.1 (G.sampleLeft e b)*
    signedTransport U (G.site e.1 (G.sampleLeft e b)) (List.replicate G.L (.inl e.2))*
    (rawSelectedFrame432 G U a (advance e.1 e.2) (G.sampleRight e b))⁻¹

def rawBondWeight432(e:Link m)(b:TagB):ℝ:=
  actualOldBoxPushWeight432 (G.decode e) b

theorem rawBondWeightUnit432(e:Link m):∑ b:TagB,rawBondWeight432 G e b=1:=
  actualOldBoxPushWeightUnit432 (G.decode e)

theorem rawBondWeightNonneg432(e:Link m)(b:TagB):0≤rawBondWeight432 G e b:=
  actualOldBoxPushWeightNonneg432 (G.decode e) b

def rawBondAverage432(U:Config n)(a:Site m→TagA)(e:Link m):QSpace:=
  actualAvg (rawConnector432 G U a e) (rawBondWeight432 G e)

/-- The literal minimum of ∑w*s(X Q^-1) is 1−norm average.
Same threshold determines likelihood and numerical branch. -/
def rawBondOK432(U:Config n)(a:Site m→TagA)(e:Link m):Prop:=
  1-‖rawBondAverage432 G U a e‖<G.δQ

theorem rawBondOKNonzero432(U:Config n)(a:Site m→TagA)(e:Link m)
    (hδ:G.δQ≤1)(hok:rawBondOK432 G U a e):
    rawBondAverage432 G U a e≠0:=by
  intro he
  unfold rawBondOK432 at hok
  rw [he,norm_zero] at hok
  linarith

/-- Half the literal squared chord objective equals the original
weighted Wilson cost. Inverting X Q^-1 to Q X^-1 leaves its
chord unchanged. The rawBondOK predicate is therefore the
actual minimum test, not a freely provided Boolean. -/
theorem rawBondCostLower432(U:Config n)(a:Site m→TagA)(e:Link m)(q:SU2):
    1-‖rawBondAverage432 G U a e‖≤
      actualObjective (rawConnector432 G U a e) (rawBondWeight432 G e) q/2:=by
  rw [actualObjectiveRead _ _ (rawBondWeightUnit432 G e)]
  have hh:=real_inner_le_norm (qvec q) (rawBondAverage432 G U a e)
  rw [qvecNorm,one_mul] at hh
  change 1-‖rawBondAverage432 G U a e‖≤
    (2-2*⟪qvec q,rawBondAverage432 G U a e⟫_ℝ)/2
  linarith

theorem rawBondCostAtMean432(U:Config n)(a:Site m→TagA)(e:Link m)
    (hn:rawBondAverage432 G U a e≠0):
    actualObjective (rawConnector432 G U a e) (rawBondWeight432 G e)
      (normalizedGroup (rawBondAverage432 G U a e) hn)/2=
      1-‖rawBondAverage432 G U a e‖:=by
  rw [actualObjectiveRead _ _ (rawBondWeightUnit432 G e)]
  let A:=rawBondAverage432 G U a e
  let q:=normalizedGroup A hn
  have hA:A=‖A‖ • qvec q:=by
    rw [normalizedGroupRead,normalizedVector,smul_smul,mul_inv_cancel₀
      (norm_ne_zero_iff.mpr hn),one_smul]
  have hinner:⟪qvec q,A⟫_ℝ=‖A‖:=by
    conv_lhs=>rw [hA]
    rw [real_inner_smul_right,real_inner_self_eq_norm_sq,qvecNorm]
    ring
  change (2-2*⟪qvec q,A⟫_ℝ)/2=1-‖A‖
  rw [hinner]
  ring

theorem rawBondOKActualCost432(U:Config n)(a:Site m→TagA)(e:Link m)(hδ:G.δQ≤1):
    rawBondOK432 G U a e↔
      ∃q:SU2,actualObjective (rawConnector432 G U a e) (rawBondWeight432 G e) q/2<G.δQ:=by
  constructor
  · intro h
    let hn:=rawBondOKNonzero432 G U a e hδ h
    exact ⟨normalizedGroup (rawBondAverage432 G U a e) hn,by
      rw [rawBondCostAtMean432 G U a e hn]
      exact h⟩
  · rintro ⟨q,hq⟩
    exact (rawBondCostLower432 G U a e q).trans_lt hq

def rawSelectedBond432(U:Config n)(a:Site m→TagA)(b:Link m→TagB)
    (hδ:G.δQ≤1)(e:Link m):SU2:=by
  classical
  exact if h:rawBondOK432 G U a e then
    normalizedGroup (rawBondAverage432 G U a e) (rawBondOKNonzero432 G U a e hδ h)
  else rawConnector432 G U a e (b e)

def rawPredictor432(U:Config n)(a:Site m→TagA)(b:Link m→TagB)(hδ:G.δQ≤1):Config m:=
  rawSelectedBond432 G U a b hδ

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
