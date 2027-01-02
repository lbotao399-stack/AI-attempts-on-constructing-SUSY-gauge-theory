import ActualFirstNativeGeneratedAffineForce432

/-! Literal complete centered rectangle and actual ordered J-box
member decoder for the shared first protected site table. All original
draw labels retained including repeated offsets. Patch bound and mean
computed from actual complete rectangle. Frame order and field are
arguments for the same registered choice; no new selected Borel fit. -/
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked Step17Source.Occupied.Reindex
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualRepairCompatiblePair851
  XuGap.ActualFrameCompletedProjector851
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 3000000
variable (L J:ℕ)

abbrev ActualFirstNativeCenteredPatch432(L J:ℕ):Type:=Fin 4→Fin (2*((J+3)*L)+1)

def actualFirstNativeCenteredPatchLift432(q:ActualFirstNativeCenteredPatch432 L J):LiftVector:=
    fun j=>((q j).val:ℤ)-(((J+3)*L:ℕ):ℤ)

theorem actualFirstNativeCenteredPatchBound432(q:ActualFirstNativeCenteredPatch432 L J)(j:Fin 4):
    |actualFirstNativeCenteredPatchLift432 L J q j|≤(((J+3)*L:ℕ):ℤ):=by
  unfold actualFirstNativeCenteredPatchLift432
  have h:((q j).val:ℤ)<(2*((J+3)*L)+1:ℕ):=by exact_mod_cast (q j).isLt
  rw [abs_le]
  constructor <;> omega

theorem actualFirstNativeVariableOffsetBound432(d:ActualFirstVariableOffsetChoice L J)(i:Fin 4):
    |actualFirstVariableOffset L J d i|≤((J*L:ℕ):ℤ):=by
  unfold actualFirstVariableOffset
  calc
    _≤∑j:Fin J,|((d j i).val:ℤ)-(((L-1)/2:ℕ):ℤ)|:=Finset.abs_sum_le_sum_abs ..
    _≤∑_:Fin J,(L:ℤ):=by
      apply Finset.sum_le_sum
      intro j _
      have h:((d j i).val:ℤ)<(L:ℤ):=by exact_mod_cast (d j i).isLt
      have hb:((L-1)/2:ℕ)≤L:=by omega
      have hb':(((L-1)/2:ℕ):ℤ)≤(L:ℤ):=by exact_mod_cast hb
      rw [abs_le]
      constructor <;> omega
    _=_:=by simp

def actualFirstNativeCenteredPatchMember432(d:ActualFirstVariableOffsetChoice L J):ActualFirstNativeCenteredPatch432 L J:=
    fun j=>⟨(actualFirstVariableOffset L J d j+(((J+3)*L:ℕ):ℤ)).toNat,by
      have h:=abs_le.mp (actualFirstNativeVariableOffsetBound432 L J d j)
      have hp:J*L≤(J+3)*L:=Nat.mul_le_mul_right L (by omega)
      have hp':((J*L:ℕ):ℤ)≤(((J+3)*L:ℕ):ℤ):=by exact_mod_cast hp
      omega⟩

theorem actualFirstNativeCenteredPatchMemberLift432(d:ActualFirstVariableOffsetChoice L J):
    actualFirstNativeCenteredPatchLift432 L J (actualFirstNativeCenteredPatchMember432 L J d)=actualFirstVariableOffset L J d:=by
  funext j
  unfold actualFirstNativeCenteredPatchMember432 actualFirstNativeCenteredPatchLift432
  dsimp only
  have h:=abs_le.mp (actualFirstNativeVariableOffsetBound432 L J d j)
  have hp:J*L≤(J+3)*L:=Nat.mul_le_mul_right L (by omega)
  have hp':((J*L:ℕ):ℤ)≤(((J+3)*L:ℕ):ℤ):=by exact_mod_cast hp
  rw [Int.toNat_of_nonneg (by omega)]
  ring

variable (N M:ℕ+)(hNM:N.val=L*M.val)
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩

def actualFirstNativeSharedCenteredPatch432(order:Site M.val→FrameOrder)(z:Site M.val→FrameVec (ActualFirstNativeCenteredPatch432 L J)):
    ActualFirstSharedProtectedSiteTable432 N M L J (I:=ActualFirstNativeCenteredPatch432 L J) where
  periodFit:=hNM
  lift:=actualFirstNativeCenteredPatchLift432 L J
  r0:=fun _=>⟨(J+3)*L,by omega⟩
  member:=actualFirstNativeCenteredPatchMember432 L J
  rootLift:=by funext j; simp [actualFirstNativeCenteredPatchLift432]
  memberLift:=actualFirstNativeCenteredPatchMemberLift432 L J
  order:=order
  z:=z

theorem actualFirstNativeSharedCenteredPatchGeometry432(order:Site M.val→FrameOrder)(z:Site M.val→FrameVec (ActualFirstNativeCenteredPatch432 L J)):
    let S:=actualFirstNativeSharedCenteredPatch432 L J N M hNM order z
    (∀q j,|S.lift q j|≤(((J+3)*L:ℕ):ℤ)) ∧
      ∀j,∑q:ActualFirstNativeCenteredPatch432 L J,(S.lift q j:ℝ)=0:=by
  constructor
  · exact actualFirstNativeCenteredPatchBound432 L J
  · intro j
    change ∑q:ActualFirstNativeCenteredPatch432 L J,((actualFirstNativeCenteredPatchLift432 L J q j:ℤ):ℝ)=0
    have h:=actualAffinePatchOffsetMean432 ((J+3)*L) j
    unfold actualFirstNativeCenteredPatchLift432
    exact_mod_cast h
end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualFirstNativeSharedCenteredPatchGeometry432
