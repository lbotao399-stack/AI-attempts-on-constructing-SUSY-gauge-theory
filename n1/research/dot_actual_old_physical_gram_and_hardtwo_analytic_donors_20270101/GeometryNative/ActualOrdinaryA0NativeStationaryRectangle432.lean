import ActualOrdinaryA0OriginalNativeCenteredRootRead432

/-! Native geometric core of the actual admitted stationary physical
rectangle (original blob 35468ac961ea78b5ad4eabfc19f319f138100110).
Original external Paper predictor data/cut module remains separate.
The actual ordered J draws are retained as tuples, not uniform
distinct lifted samples. This chosen stationary rectangle is not a
substitution for the sampled moving raw protected patches. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
open scoped BigOperators
noncomputable section

def actualA0NativeStationaryPatchRadius432(step:ActualOrdinaryHistoryStep):ℕ:=
  (step.J+3)*step.L-1

abbrev ActualA0NativeStationaryRectangle432(step:ActualOrdinaryHistoryStep):Type:=
  Fin 4→Fin (2*actualA0NativeStationaryPatchRadius432 step+1)

def actualA0NativeStationaryRectangleLift432(step:ActualOrdinaryHistoryStep)
    (x:ActualA0NativeStationaryRectangle432 step):LiftVector:=
  fun k=>((x k).val:ℤ)-(actualA0NativeStationaryPatchRadius432 step:ℤ)

def actualA0NativeStationaryRectangleRoot432(step:ActualOrdinaryHistoryStep):
    ActualA0NativeStationaryRectangle432 step:=
  fun _=>⟨actualA0NativeStationaryPatchRadius432 step,by omega⟩

theorem actualA0NativeStationaryRectangleRootLift432(step:ActualOrdinaryHistoryStep):
    actualA0NativeStationaryRectangleLift432 step (actualA0NativeStationaryRectangleRoot432 step)=0:=by
  funext k;simp [actualA0NativeStationaryRectangleLift432,actualA0NativeStationaryRectangleRoot432]

theorem actualA0NativeStationaryRectangleLiftBounds432(step:ActualOrdinaryHistoryStep)
    (x:ActualA0NativeStationaryRectangle432 step)(k:Fin 4):
    |actualA0NativeStationaryRectangleLift432 step x k|≤(actualA0NativeStationaryPatchRadius432 step:ℤ):=by
  have h:=(x k).isLt
  unfold actualA0NativeStationaryRectangleLift432
  apply abs_le.mpr
  omega

theorem actualA0NativeStationaryRectangleLiftInjective432(step:ActualOrdinaryHistoryStep):
    Function.Injective (actualA0NativeStationaryRectangleLift432 step):=by
  intro x y h
  funext k;apply Fin.ext
  have he:=congrFun h k
  unfold actualA0NativeStationaryRectangleLift432 at he
  omega

def actualA0NativeStationaryRectangleMember432(step:ActualOrdinaryHistoryStep)
    (z:LiftVector)(hz:∀k,|z k|≤(actualA0NativeStationaryPatchRadius432 step:ℤ)):
    ActualA0NativeStationaryRectangle432 step:=
  fun k=>⟨(z k+(actualA0NativeStationaryPatchRadius432 step:ℤ)).toNat,by
    have h:=abs_le.mp (hz k);omega⟩

theorem actualA0NativeStationaryRectangleMemberLift432(step:ActualOrdinaryHistoryStep)
    (z:LiftVector)(hz:∀k,|z k|≤(actualA0NativeStationaryPatchRadius432 step:ℤ)):
    actualA0NativeStationaryRectangleLift432 step
      (actualA0NativeStationaryRectangleMember432 step z hz)=z:=by
  funext k
  unfold actualA0NativeStationaryRectangleLift432 actualA0NativeStationaryRectangleMember432
  have h:=abs_le.mp (hz k)
  change (↑((z k+(actualA0NativeStationaryPatchRadius432 step:ℤ)).toNat):ℤ)-_=z k
  rw [Int.toNat_of_nonneg (by omega)]
  omega

abbrev ActualA0NativeStationaryDraw432(step:ActualOrdinaryHistoryStep):Type:=
  Fin step.J→Fin 4→Fin step.L

def actualA0NativeStationaryDrawOffset432(step:ActualOrdinaryHistoryStep)
    (d:ActualA0NativeStationaryDraw432 step):LiftVector:=
  fun k=>∑j:Fin step.J,(((d j k).val:ℤ)-(((step.L-1)/2:ℕ):ℤ))

theorem actualA0NativeStationaryDrawOffsetBound432(step:ActualOrdinaryHistoryStep)
    (d:ActualA0NativeStationaryDraw432 step)(k:Fin 4):
    |actualA0NativeStationaryDrawOffset432 step d k|≤(actualA0NativeStationaryPatchRadius432 step:ℤ):=by
  have hL:0<step.L:=step.hL
  have hslot(j:Fin step.J):
      |((d j k).val:ℤ)-(((step.L-1)/2:ℕ):ℤ)|≤(step.L:ℤ):=by
    have hj:=(d j k).isLt
    apply abs_le.mpr
    omega
  unfold actualA0NativeStationaryDrawOffset432
  calc
    _≤∑j:Fin step.J,|((d j k).val:ℤ)-(((step.L-1)/2:ℕ):ℤ)|:=Finset.abs_sum_le_sum_abs _ _
    _≤∑j:Fin step.J,(step.L:ℤ):=Finset.sum_le_sum fun j _=>hslot j
    _=(step.J:ℤ)*(step.L:ℤ):=by simp [nsmul_eq_mul]
    _≤_:=by
      unfold actualA0NativeStationaryPatchRadius432
      have h:(0:ℤ)<step.L:=by exact_mod_cast hL
      have hpos:1≤(step.J+3)*step.L:=Nat.succ_le_of_lt (Nat.mul_pos (by omega) hL)
      rw [Nat.cast_sub hpos]
      push_cast
      nlinarith

def actualA0NativeStationaryDrawMember432(step:ActualOrdinaryHistoryStep)
    (d:ActualA0NativeStationaryDraw432 step):ActualA0NativeStationaryRectangle432 step:=
  actualA0NativeStationaryRectangleMember432 step (actualA0NativeStationaryDrawOffset432 step d)
    (actualA0NativeStationaryDrawOffsetBound432 step d)

theorem actualA0NativeStationaryDrawMemberLift432(step:ActualOrdinaryHistoryStep)
    (d:ActualA0NativeStationaryDraw432 step):
    actualA0NativeStationaryRectangleLift432 step (actualA0NativeStationaryDrawMember432 step d)=
      actualA0NativeStationaryDrawOffset432 step d:=
  actualA0NativeStationaryRectangleMemberLift432 step _ _

variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable (step:ActualOrdinaryHistoryStep)(hNM:N.val=step.L*M.val)

theorem actualA0NativeStationaryCentralOffsetBound432(x:A0NativeSite432 N)(k:Fin 4):
    |actualA0NativeCenteredOffset432 step x k|≤(actualA0NativeStationaryPatchRadius432 step:ℤ):=by
  have h:=actualA0NativeCenteredOffsetAbs432 step x k
  have hl:step.L≤actualA0NativeStationaryPatchRadius432 step:=by
    unfold actualA0NativeStationaryPatchRadius432
    have hh:=step.hL
    have he:=Nat.mul_le_mul_right step.L (show 2≤step.J+3 by omega)
    omega
  have hh: |actualA0NativeCenteredOffset432 step x k|≤(step.L:ℤ):=by
    unfold actualA0NativeCenteredOffset432
    have hm:=Nat.mod_lt (x k).val step.hL
    apply abs_le.mpr
    omega
  exact hh.trans (by exact_mod_cast hl)

def actualA0NativeStationaryCentralMember432(x:A0NativeSite432 N):ActualA0NativeStationaryRectangle432 step:=
  actualA0NativeStationaryRectangleMember432 step (actualA0NativeCenteredOffset432 step x)
    (actualA0NativeStationaryCentralOffsetBound432 step x)

include hNM

/-- Actual chosen stationary rectangle hmember: the true centered
root plus the literal central-member lift is exactly the actual
fine point. This is the native coordinate identity underlying the
original external ActualOrdinaryJointPatchRead hmember. -/
theorem actualA0NativeStationaryCentralMemberCoord432(x:A0NativeSite432 N)(k:Fin 4):
    actualA0NativeCenteredRootSite432 (N:=N) step
        (actualA0NativeStationaryParent432 (M:=M) step x) k+
      (actualA0NativeStationaryRectangleLift432 step (actualA0NativeStationaryCentralMember432 step x) k:ZMod N.val)=
        x k:=by
  unfold actualA0NativeStationaryCentralMember432
  rw [actualA0NativeStationaryRectangleMemberLift432,actualA0NativeCenteredRootSite432]
  have hh:=actualA0NativePhysicalCenteredCoord432 step hNM x k
  have he:=congrArg (fun t:ℤ=>(t:ZMod N.val)) hh
  simp only [Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_natCast,ZMod.natCast_zmod_val] at he
  simp only [Nat.cast_add,Nat.cast_mul]
  linear_combination -he

theorem actualA0NativeStationaryCentralMemberSignedEnd432(x:A0NativeSite432 N):
    endSigned (actualA0OriginalNativeSiteOfCoord432
      (actualA0NativeCenteredRootSite432 step (actualA0NativeStationaryParent432 (M:=M) step x)))
      (canonicalRoute (actualA0NativeStationaryRectangleLift432 step
        (actualA0NativeStationaryCentralMember432 step x)))=
      actualA0OriginalNativeSiteOfCoord432 x:=by
  rw [←actualA0OriginalNativeSiteCoordInv432 (endSigned _ _)]
  congr 1
  funext k
  rw [actualA0OriginalNativeSignedEndCoord432,actualA0OriginalNativeCoordSite432,canonicalRoute_net]
  exact actualA0NativeStationaryCentralMemberCoord432 step hNM x k

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualA0NativeStationaryRectangleLiftInjective432
#print axioms Step17Source.Occupied.Marked.actualA0NativeStationaryDrawMemberLift432
#print axioms Step17Source.Occupied.Marked.actualA0NativeStationaryCentralMemberCoord432
#print axioms Step17Source.Occupied.Marked.actualA0NativeStationaryCentralMemberSignedEnd432
