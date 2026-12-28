import XuGap.ActualLocalRowFar
import XuGap.ActualPairCenterSplit
noncomputable section
open Set Filter Topology
open scoped InnerProductSpace
namespace XuGap
variable {H ι L:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 [Group L] [TopologicalSpace L] {S:JointSpectrum H} (X:ContinuumSector S L ι)
theorem actualLocalRow_mono {O V:Set Momentum} (h:O⊆V) (p:Bool):
    actualLocalLinearRow X.fields O p≤actualLocalLinearRow X.fields V p:=by
  unfold actualLocalLinearRow
  apply Submodule.span_mono
  rintro A ⟨i,f,hf,hfs,hpar,rfl⟩
  exact ⟨i,f,hf,hfs.trans h,hpar,rfl⟩

theorem actualLocalRow_evenProduct_farField {O:Set Momentum} (hO:IsCompact O)
    (A B:Module.End ℂ S.resolution.smooth)
    (hA:A∈actualLocalLinearRow X.fields O true) (hB:B∈actualLocalLinearRow X.fields O true)
    (W:CoreField S.resolution.smooth) (hW:W∈X.fields.fields univ) (x:Momentum):
    ∀ᶠ n:ℕ in atTop,Commute (S.shiftCore (spaceRay n+x) (A*B)) W.act:=by
  obtain ⟨i,f,hf,_,rfl⟩:=hW
  have hw:(X.fields.smear i f).act∈actualLocalLinearRow X.fields (tsupport f) (X.fields.parity i):=
    Submodule.subset_span ⟨i,f,hf,Subset.rfl,rfl,rfl⟩
  exact actualLocalRow_evenProduct_far X hO hf A B _ (X.fields.parity i) hA hB hw x
theorem actualLocalRow_pair_far {O:Set Momentum} (hO:IsCompact O)
    (A B:Module.End ℂ S.resolution.smooth)
    (hA:A∈actualLocalLinearRow X.fields O true) (hB:B∈actualLocalLinearRow X.fields O true)
    (d:Spatial) (W:CoreField S.resolution.smooth) (hW:W∈X.fields.fields univ) (x:Momentum):
    (∀ᶠ n:ℕ in atTop,Commute (S.shiftCore (spaceRay n+x) (actualSpatialPair (S:=S) A B 0 d)) W.act)∧
    (∀ᶠ n:ℕ in atTop,Commute (S.shiftCore (spaceRay n+x) (actualSpatialPairStar (S:=S) A B 0 d)) W.act):=by
  let V:=O∪translated (spaceVector d) O
  have hV:IsCompact V:=hO.union (translated_compact _ hO)
  have ha0:A∈actualLocalLinearRow X.fields V true:=actualLocalRow_mono X subset_union_left true hA
  have hb0:B∈actualLocalLinearRow X.fields V true:=actualLocalRow_mono X subset_union_left true hB
  have ha:S.shiftCore (spaceVector d) A∈actualLocalLinearRow X.fields V true:=
    actualLocalRow_mono X subset_union_right true (actualLocalRow_shift X O true A hA _)
  have hb:S.shiftCore (spaceVector d) B∈actualLocalLinearRow X.fields V true:=
    actualLocalRow_mono X subset_union_right true (actualLocalRow_shift X O true B hB _)
  constructor
  · filter_upwards [actualLocalRow_evenProduct_farField X hV B _ hb0 ha W hW x,
      actualLocalRow_evenProduct_farField X hV _ B ha hb0 W hW x] with n h1 h2
    unfold actualSpatialPair actualSpatialOdd
    simp only [map_zero,actualPairShiftCore_zero,actualPairShiftCore_add]
    exact h1.add_left h2
  · filter_upwards [actualLocalRow_evenProduct_farField X hV _ A hb ha0 W hW x,
      actualLocalRow_evenProduct_farField X hV A _ ha0 hb W hW x] with n h1 h2
    unfold actualSpatialPairStar actualSpatialPair actualSpatialOdd
    simp only [map_zero,actualPairShiftCore_zero,actualPairShiftCore_add]
    exact h1.add_left h2

theorem actualLocalRow_centerPair_far {O:Set Momentum} (hO:IsCompact O)
    (A B:Module.End ℂ S.resolution.smooth)
    (hA:A∈actualLocalLinearRow X.fields O true) (hB:B∈actualLocalLinearRow X.fields O true)
    (d:Spatial) (W:CoreField S.resolution.smooth) (hW:W∈X.fields.fields univ) (x:Momentum):
    (∀ᶠ n:ℕ in atTop,Commute (S.shiftCore (spaceRay n+x) (actualCenteredCore X (actualPairReal (S:=S) A B d))) W.act)∧
    (∀ᶠ n:ℕ in atTop,Commute (S.shiftCore (spaceRay n+x) (actualCenteredCore X (actualPairImag (S:=S) A B d))) W.act):=by
  obtain ⟨hR,hI⟩:=actualLocalRow_pair_far X hO A B hA hB d W hW x
  have hone (y:Momentum):S.shiftCore y (1:Module.End ℂ S.resolution.smooth)=1:=by
    unfold JointSpectrum.shiftCore
    rw [mul_one,←actualPairMoveCore_add,add_neg_cancel,actualPairMoveCore_zero]
  have hs (y:Momentum) (c:ℂ) (D:Module.End ℂ S.resolution.smooth):
      S.shiftCore y (c • D)=c • S.shiftCore y D:=by
    unfold JointSpectrum.shiftCore
    rw [mul_smul_comm,smul_mul_assoc]
  have hsub (y:Momentum) (D F:Module.End ℂ S.resolution.smooth):
      S.shiftCore y (D-F)=S.shiftCore y D-S.shiftCore y F:=by
    unfold JointSpectrum.shiftCore
    rw [mul_sub,sub_mul]
  constructor
  · filter_upwards [hR,hI] with n h1 h2
    unfold actualCenteredCore actualPairReal
    rw [hsub,hs,hs,actualPairShiftCore_add,hone]
    exact ((h1.add_left h2).smul_left _).sub_left ((Commute.one_left W.act).smul_left _)
  · filter_upwards [hR,hI] with n h1 h2
    unfold actualCenteredCore actualPairImag
    rw [hsub,hs,hs,hsub,hone]
    exact ((h1.sub_left h2).smul_left _).sub_left ((Commute.one_left W.act).smul_left _)
#print axioms XuGap.actualLocalRow_mono
#print axioms XuGap.actualLocalRow_evenProduct_farField
#print axioms XuGap.actualLocalRow_pair_far
#print axioms XuGap.actualLocalRow_centerPair_far
end XuGap
