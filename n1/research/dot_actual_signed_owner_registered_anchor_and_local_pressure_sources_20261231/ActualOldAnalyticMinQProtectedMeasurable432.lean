import ActualOldReverseRawPredictorBondMeasurable432
import B7ActualOldAnalyticMinQ432

/-! Measurable extension of the actual original analytic
minimum on its own complete protected unique-minimum domain.
This need not coincide with the raw tagged branch: the
analytic short exponent continues past the raw t/m cuts.
No tag fallback or raw-selector equality. -/
namespace XuGap.ActualOldReverseRawTaggedPredictor432
open ActualFiniteSU2OverlapU01 ActualNativeSignedPathStokes948
  ActualPredictorTrueMean851
open Set MeasureTheory scoped BigOperators
noncomputable section
variable {n m:ℕ}[NeZero n][NeZero m]
variable {Patch Order TagA TagB Box Edge Face:Type*}
 [Fintype Patch][Fintype Order][Nonempty Order][Fintype TagA][Nonempty TagA]
 [Fintype TagB][Nonempty TagB][Fintype Box][Nonempty Box][Fintype Edge][Fintype Face]
variable {JN:ℕ}
variable (G:RawPredictorGeometry (n:=n)(m:=m)(Patch:=Patch)(Order:=Order)
  (TagA:=TagA)(TagB:=TagB)(Box:=Box)(Edge:=Edge)(Face:=Face) JN)
variable (Good:Site m→Set (Config n))
variable (hGood:∀y,MeasurableSet (Good y))
variable (hUnique:∀y U,U∈Good y→∀f:Patch→SU2,
      (U,f)∈rawMinRelation432 G y→f=rawRootedMin432 G U y)

def actualOldAnalyticMinFrameExtension432(U:Config n)(y:Site m)(i:Patch):SU2:=by
  classical
  exact if U∈Good y then rawRootedMin432 G U y i else 1

include hGood hUnique in
theorem actualOldAnalyticMinFrameExtensionMeasurable432(y:Site m)(i:Patch):
    Measurable (fun U:Config n=>actualOldAnalyticMinFrameExtension432 G Good U y i):=by
  classical
  apply measurable_of_isClosed
  intro C hc
  let P:=Prod.fst '' (rawMinRelation432 G y ∩ {v:Config n×(Patch→SU2)|v.2 i∈C})
  have hp:MeasurableSet P:=(rawMinProjectionClosed432 G y i C hc).measurableSet
  have he:(fun U:Config n=>actualOldAnalyticMinFrameExtension432 G Good U y i) ⁻¹' C=
    (Good y∩P)∪((Good y)ᶜ ∩ (fun _ :Config n=>(1:SU2)) ⁻¹' C):=by
    ext U
    by_cases h:U∈Good y
    · have hP:U∈P↔rawRootedMin432 G U y i∈C:=by
        constructor
        · rintro ⟨⟨U',f⟩,⟨hf,hc'⟩,rfl⟩
          rw [←hUnique y U' h f hf];exact hc'
        · intro hm
          exact ⟨(U,rawRootedMin432 G U y),
            ⟨⟨rawRootedMinRoot432 G U y,rawRootedMinCost432 G U y⟩,hm⟩,rfl⟩
      simp [actualOldAnalyticMinFrameExtension432,h,hP]
    · simp [actualOldAnalyticMinFrameExtension432,h]
  rw [he]
  exact ((hGood y).inter hp).union ((hGood y).compl.inter (measurable_const hc.measurableSet))

def actualOldAnalyticMinConnectorExtension432(U:Config n)(e:Link m)(b:TagB):SU2:=
  actualOldAnalyticMinFrameExtension432 G Good U e.1 (G.sampleLeft e b)*
    signedTransport U (G.site e.1 (G.sampleLeft e b)) (List.replicate G.L (.inl e.2))*
    (actualOldAnalyticMinFrameExtension432 G Good U (advance e.1 e.2) (G.sampleRight e b))⁻¹

include hGood hUnique in
theorem actualOldAnalyticMinConnectorExtensionMeasurable432(e:Link m)(b:TagB):
    Measurable (fun U:Config n=>actualOldAnalyticMinConnectorExtension432 G Good U e b):=by
  unfold actualOldAnalyticMinConnectorExtension432
  exact ((actualOldAnalyticMinFrameExtensionMeasurable432 G Good hGood hUnique _ _).mul
      (rawSignedTransportContinuous432 _ _).measurable).mul
    (actualOldAnalyticMinFrameExtensionMeasurable432 G Good hGood hUnique _ _).inv

def actualOldAnalyticMinQExtension432(U:Config n)(e:Link m):SU2:=
  rawNormalizedGroupZero432
    (actualAvg (actualOldAnalyticMinConnectorExtension432 G Good U e) (rawBondWeight432 G e))

include hGood hUnique in
theorem actualOldAnalyticMinQExtensionMeasurable432:
    Measurable (actualOldAnalyticMinQExtension432 G Good):=by
  apply measurable_pi_lambda _
  intro e
  apply Measurable.comp rawNormalizedGroupMeasurable432
  unfold actualAvg
  exact Finset.measurable_sum _ (fun b _=>measurable_const.smul
    (rawQvecContinuous432.measurable.comp
      (actualOldAnalyticMinConnectorExtensionMeasurable432 G Good hGood hUnique e b)))

/-- Exact original analytic connector, same all samples and
pushforward weights. The equality is local to BOTH actual
endpoint minimizer domains (no global intact field needed).
No claim raw selected bond or raw scalar row equal here. -/
theorem actualOldAnalyticMinQExtension_eq432(U:Config n)(e:Link m)
    (hl:U∈Good e.1)(hr:U∈Good (advance e.1 e.2)):
    actualOldAnalyticMinQExtension432 G Good U e=actualOldAnalyticMinQ432 G U e:=by
  have he:actualOldAnalyticMinConnectorExtension432 G Good U e=
    actualOldAnalyticMinConnector432 G U e:=by
    funext b
    simp [actualOldAnalyticMinConnectorExtension432,actualOldAnalyticMinConnector432,
      actualOldAnalyticMinFrameExtension432,hl,hr]
  unfold actualOldAnalyticMinQExtension432 actualOldAnalyticMinQ432
    actualOldAnalyticMinAverage432 rawNormalizedGroupZero432
  rw [he]

end
end XuGap.ActualOldReverseRawTaggedPredictor432
