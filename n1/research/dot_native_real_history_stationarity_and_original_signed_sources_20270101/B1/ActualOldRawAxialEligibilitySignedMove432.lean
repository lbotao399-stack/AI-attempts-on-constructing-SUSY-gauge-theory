import ActualOldRawConnectorSignedPhysical432

/-! Actual original full axial eligibility roster covariance.
Every internal positive edge and sorted face is transported
bijectively by true physical lifted geometry. Negative answers
and true eligibility denominator preserved, no weak field
assumption. Source-only. -/
namespace XuGap.ActualOldReverseRawTaggedPredictor432
open ActualFiniteSU2OverlapU01 ActualNativeCurvatureChord851
  ActualNativeSignedRootedPredictor851
open scoped BigOperators
noncomputable section
variable {n m:ℕ}[NeZero n][NeZero m]
variable {Patch Order TagA TagB Box Edge Face:Type*}
 [Fintype Patch][Fintype Order][Nonempty Order][Fintype TagA][Nonempty TagA]
 [Fintype TagB][Nonempty TagB][Fintype Box][Nonempty Box][Fintype Edge][Fintype Face]
variable {JN:ℕ}
variable (G G':RawPredictorGeometry (n:=n)(m:=m)(Patch:=Patch)(Order:=Order)
  (TagA:=TagA)(TagB:=TagB)(Box:=Box)(Edge:=Edge)(Face:=Face) JN)
variable (U U':Config n)(y y':Site m)(EA:TagA≃TagA)(EE:Edge≃Edge)(EF:Face≃Face)

def actualOldRawAxialEdgeResidual432
    (Q:RawPredictorGeometry (n:=n)(m:=m)(Patch:=Patch)(Order:=Order)
      (TagA:=TagA)(TagB:=TagB)(Box:=Box)(Edge:=Edge)(Face:=Face) JN)
    (V:Config n)(s:Site m)(a:TagA)(e:Edge):SU2:=
  rawAxial432 Q V s a (Q.edgeStart s e)*
    V (Q.site s (Q.edgeStart s e),Q.edgeAxis s e)*
    (rawAxial432 Q V s a (Q.edgeEnd s e))⁻¹

def actualOldRawPatchFaceChord432
    (Q:RawPredictorGeometry (n:=n)(m:=m)(Patch:=Patch)(Order:=Order)
      (TagA:=TagA)(TagB:=TagB)(Box:=Box)(Edge:=Edge)(Face:=Face) JN)
    (V:Config n)(s:Site m)(p:Face):ℝ:=
  chord (plaquetteGroup V (Q.face s p).1 (Q.face s p).2.1 (Q.face s p).2.2)

/-- Forward/reversed edge frame residual at its actual root
gauge. This is why the original sum in eligibility has the
same numerical value under the actual positive-edge decoder. -/
theorem actualOldRawAxialEdgeResidualChordMove432
    (root:SU2)(reverse:Bool)(a:TagA)(e:Edge)
    (h:actualOldRawAxialEdgeResidual432 G' U' y' (EA a) (EE e)=
      actualOldRawConnectorMove432 root root reverse
        (actualOldRawAxialEdgeResidual432 G U y a e)):
    chord (actualOldRawAxialEdgeResidual432 G' U' y' (EA a) (EE e))=
      chord (actualOldRawAxialEdgeResidual432 G U y a e):=by
  rw [h]
  cases reverse
  · change chord (root*actualOldRawAxialEdgeResidual432 G U y a e*root⁻¹)=_
    exact actualOldRawChordConjugate432 _ _
  · change chord (root*(actualOldRawAxialEdgeResidual432 G U y a e)⁻¹*root⁻¹)=_
    rw [actualOldRawChordConjugate432,chordInv]

theorem actualOldRawSiteEligibleMove432
    (hCn:G'.Cn=G.Cn)
    (hE:∀a e,chord (actualOldRawAxialEdgeResidual432 G' U' y' (EA a) (EE e))=
      chord (actualOldRawAxialEdgeResidual432 G U y a e))
    (hF:∀p,actualOldRawPatchFaceChord432 G' U' y' (EF p)=actualOldRawPatchFaceChord432 G U y p)
    (a:TagA):
    rawSiteEligible432 G' U' y' (EA a)↔rawSiteEligible432 G U y a:=by
  change (∑e:Edge,chord (actualOldRawAxialEdgeResidual432 G' U' y' (EA a) e))≤
      G'.Cn*(∑p:Face,actualOldRawPatchFaceChord432 G' U' y' p)↔
    (∑e:Edge,chord (actualOldRawAxialEdgeResidual432 G U y a e))≤
      G.Cn*(∑p:Face,actualOldRawPatchFaceChord432 G U y p)
  rw [←EE.sum_comp,←EF.sum_comp,hCn]
  simp_rw [hE,hF]

end
end XuGap.ActualOldReverseRawTaggedPredictor432
