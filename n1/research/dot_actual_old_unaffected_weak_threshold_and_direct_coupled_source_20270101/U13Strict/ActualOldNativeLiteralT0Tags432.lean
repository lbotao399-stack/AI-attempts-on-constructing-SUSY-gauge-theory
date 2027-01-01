import ActualOldNativeLiteralCenteredT0432
import ActualOldNativeRawTagWeightCore432

/-! Literal §7.1 finite label roster and weighted smoothed positions.
Axial alternatives are the complete patch/order product, not a quotient
by equality of selected fields. Bond alternatives are the distinct
lifted smoothing positions; each retains the exact ordered draw push
weight. No equality with a separately supplied tag roster is presumed. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked
open XuGap XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators

abbrev ActualOldNativeT0AxialTag432(L J:ℕ):Type:=
  ActualOldNativeT0Label432 L J × FrameOrder

abbrev ActualOldNativeT0BondTag432(L J:ℕ):Type:=
  {u:ActualOldNativeT0Label432 L J//∃d:ActualFirstVariableOffsetChoice L J,
      actualOldNativeT0Member432 L J d=u}

noncomputable instance actualOldNativeT0BondTagFintype432(L J:ℕ):
    Fintype (ActualOldNativeT0BondTag432 L J):=Fintype.ofFinite _

def actualOldNativeT0BondDecode432(L J:ℕ)(d:ActualFirstVariableOffsetChoice L J):
    ActualOldNativeT0BondTag432 L J:=⟨actualOldNativeT0Member432 L J d,⟨d,rfl⟩⟩

theorem actualOldNativeT0BondDecodeSurj432(L J:ℕ):
    Function.Surjective (actualOldNativeT0BondDecode432 L J):=by
  intro t
  obtain ⟨d,hd⟩:=t.property
  exact ⟨d,Subtype.ext hd⟩

theorem actualOldNativeT0BondTagNonempty432(L J:ℕ)(hL:0<L):
    Nonempty (ActualOldNativeT0BondTag432 L J):=
  ⟨actualOldNativeT0BondDecode432 L J (fun _ _=>⟨0,hL⟩)⟩

theorem actualOldNativeT0BondDecodeMember432(L J:ℕ)(d:ActualFirstVariableOffsetChoice L J):
    (actualOldNativeT0BondDecode432 L J d).val=actualOldNativeT0Member432 L J d:=rfl

theorem actualOldNativeT0BondTagLift432 (L J:ℕ)(t:ActualOldNativeT0BondTag432 L J):
    ∃d:ActualFirstVariableOffsetChoice L J,
      actualOldNativeT0Lift432 L J t.val=actualFirstVariableOffset L J d:=by
  obtain ⟨d,hd⟩:=t.property
  exact ⟨d,hd ▸ actualOldNativeT0MemberLift432 L J d⟩

theorem actualOldNativeT0BondWeightPositive432(L J:ℕ)(hL:0<L)(t:ActualOldNativeT0BondTag432 L J):
    0<actualOldBoxPushWeight432 (actualOldNativeT0BondDecode432 L J) t:=by
  classical
  letI : Nonempty (ActualFirstVariableOffsetChoice L J):=⟨fun _ _=>⟨0,hL⟩⟩
  obtain ⟨d,hd⟩:=actualOldNativeT0BondDecodeSurj432 L J t
  let f:ActualFirstVariableOffsetChoice L J→ℝ:=fun c=>
    @ite ℝ (actualOldNativeT0BondDecode432 L J c=t)
      (Classical.propDecidable _) (actualOldUniformReference432 (ActualFirstVariableOffsetChoice L J) c) 0
  change 0<∑c,f c
  have hterm:0<actualOldUniformReference432 (ActualFirstVariableOffsetChoice L J) d:=by
    unfold actualOldUniformReference432
    positivity
  have hle:f d≤∑c,f c:=Finset.single_le_sum (f:=f) (s:=Finset.univ) (fun c _=>by
    dsimp [f]
    split
    · exact actualOldUniformReferenceNonneg432 _ _
    · exact le_rfl) (Finset.mem_univ d)
  have he:f d=actualOldUniformReference432 (ActualFirstVariableOffsetChoice L J) d:=by
    dsimp [f];rw [if_pos hd]
  rw [he] at hle
  exact hterm.trans_le hle

theorem actualOldNativeT0BondWeightUnit432(L J:ℕ)(hL:0<L):
    ∑t:ActualOldNativeT0BondTag432 L J,actualOldBoxPushWeight432 (actualOldNativeT0BondDecode432 L J) t=1:=by
  letI : Nonempty (ActualFirstVariableOffsetChoice L J):=⟨fun _ _=>⟨0,hL⟩⟩
  exact actualOldBoxPushWeightUnit432 _

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldNativeT0BondDecodeSurj432
#print axioms Step17Source.Occupied.HardTwo.actualOldNativeT0BondTagLift432
#print axioms Step17Source.Occupied.HardTwo.actualOldNativeT0BondWeightPositive432
#print axioms Step17Source.Occupied.HardTwo.actualOldNativeT0BondWeightUnit432
