import ActualOldSignedSliceTreeUniformReference432
import ActualOldNativeSignedHaarIntegral432
import ActualOldReverseCompleteRawRecordConstructor432
import ActualOldRawCanonicalSignedActualPredictorLikelihood432

/-! Actual complete original reverse outer reference,
uniform canonical site/bond tags + independent order law,
one full frozen-Haar physical link padding. Physical
moving-U likelihood remains in the numerical observer.
The observer may already incorporate all correlated RHS xi
and inner Used numerical coefficients. Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualOldReverseRawTaggedPredictor432
  XuGap.ActualStationaryCompleteRawRead944
  XuGap.ActualCompleteRepairTreeLiftSeamSource
open MeasureTheory XuGap.SeaTranslations
open scoped BigOperators
noncomputable section
variable {N M:ℕ+}{n:ℕ}{TagA TagB J S:Type}
  [Fintype TagA][Nonempty TagA][Fintype TagB][Nonempty TagB][Fintype J]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local notation "Tag"=>OriginalWholeTag944 M.val TagA TagB (Site M.val→FrameOrder)
variable (cutF:Paper.Lattice N)(cutC:Paper.Lattice M)(h:ActualFirstSignedChannel432)
variable (EA:TagA≃TagA)(EB:TagB≃TagB)

def actualOldSignedReverseWholeTagEquiv432:Tag≃Tag:=
  Equiv.prodCongr
    (actualOldRawTagArrayEquiv432 (actualOldSignedNativeOrientedStartEquiv432 cutC h)
      (fun _=>EA))
    (Equiv.prodCongr
      (actualOldRawTagArrayEquiv432 (actualOldSignedNativeStoredEquiv432 cutC h)
        (fun _=>EB)) (actualOldSignedTreeTagEquiv432 cutC h))

def actualOldReverseUniformTreeReferenceWeight432(r:Tag):ℝ:=
  (∏y:Site M.val,actualOldUniformReference432 TagA (r.1 y))*
    (∏e:Link M.val,actualOldUniformReference432 TagB (r.2.1 e))*
      actualOldWholeTreeWeight432 (Equiv.refl _)
        (fun (_:Site M.val)=>actualOldUniformReference432 FrameOrder) r.2.2

theorem actualOldSignedReverseWholeTagWeight432(r:Tag):
    actualOldReverseUniformTreeReferenceWeight432 (actualOldSignedReverseWholeTagEquiv432 cutC h EA EB r)=
      actualOldReverseUniformTreeReferenceWeight432 r:=by
  unfold actualOldReverseUniformTreeReferenceWeight432
    actualOldSignedReverseWholeTagEquiv432
  simp only [Equiv.prodCongr_apply,actualOldSignedSliceTreeUniformWeight432]
  rfl

/-- Exact original complete finite tag + full physical Haar
array reindex. Observer equality under this joint change is
a genuine numerical receipt; the theorem itself does not
re-sample or split correlated observer factors. -/
theorem actualOldSignedReverseWholeOuterRawIntegral432
    (F:Tag→Config N.val→ℂ):
    (∑r:Tag, (∫U, F r U ∂linkMeasure N.val)*
      (actualOldReverseUniformTreeReferenceWeight432 r:ℂ))=
    ∑r:Tag, (∫U, F (actualOldSignedReverseWholeTagEquiv432 cutC h EA EB r)
      (actualOldOrdinarySignedNativeField432 N cutF U h)∂linkMeasure N.val)*
        (actualOldReverseUniformTreeReferenceWeight432 r:ℂ):=by
  rw [←(actualOldSignedReverseWholeTagEquiv432 cutC h EA EB).sum_comp]
  apply Finset.sum_congr rfl
  intro r _
  rw [actualOldSignedReverseWholeTagWeight432,actualOldNativeSignedHaarIntegral432]

/-- Literal original full reverse raw reference read with
proof-padding J. Unused coordinates integrate out under
the existing originalRawRosterMarginal944; the D.Q=1 and
y=0 container never supply physical Q or physical beta. -/
theorem actualOldReverseFullRawReferencePhysicalPadRead432
    (U:S→Config n)(x:S)(F:Tag→Config N.val→ℂ)
    (hF:∀r:Tag,Integrable (fun v:(Link N.val⊕J)→SU2=>F r (v∘Sum.inl))
      (Measure.pi fun _:(Link N.val⊕J)=>gaugeHaar)):
    (actualOldReverseFullRawReference432 (n:=n) (m:=M.val) (A:=TagA)(B:=TagB)
      (T:=FrameOrder)(I:=Link N.val)(J:=J) U
      (fun (_:Site M.val)=>actualOldUniformReference432 FrameOrder)
      (fun _=>actualOldUniformReferenceUnit432 FrameOrder)).read
      (fun ω=>F ω.1 (ω.2∘Sum.inl)) x=
    ∑r:Tag,(∫v:Config N.val,F r v ∂linkMeasure N.val)*
      (actualOldReverseUniformTreeReferenceWeight432 r:ℂ):=by
  let D:=actualOldReverseFullRawReference432 (m:=M.val) (A:=TagA)(B:=TagB)
    (T:=FrameOrder)(I:=Link N.val)(J:=J) U
    (fun (_:Site M.val)=>actualOldUniformReference432 FrameOrder)
    (fun _=>actualOldUniformReferenceUnit432 FrameOrder)
  have hD:D.Adm (fun ω=>F ω.1 (ω.2∘Sum.inl)):=hF
  rw [complete_raw_link_marginal D (by norm_num) _ hD x F (by intros;rfl)]
  apply Finset.sum_congr rfl
  intro r _
  simp [actualOldFrozenHaarRosterDensityZero432,actualOldReverseUniformTreeReferenceWeight432,
    D,actualOldReverseFullRawReference432,actualOldReverseUniformOuterRawStep432,
    originalWholeWeight944,linkMeasure]

end
end Step17Source.Occupied.Marked
