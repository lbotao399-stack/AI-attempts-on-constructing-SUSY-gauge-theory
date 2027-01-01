import ActualOldSharedProtectedSiteGeometryCoreUnified432
import ActualOldNativePatchAllRouteLength432

/-! Original §7.1 complete centered patch, side (2J+6)L rounded up odd.
This supplies the literal finite label geometry, not an assumed identification
with an independently installed physical frame table. Ordered J-fold draws
retain their multiplicities; the member map is their exact lifted position. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
 XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualFrameCompletedProjector851
open scoped BigOperators
def actualOldNativeT0Radius432 (L J:ℕ):ℕ:=(J+3)*L
abbrev ActualOldNativeT0Label432 (L J:ℕ):Type:=Fin 4→Fin (2*actualOldNativeT0Radius432 L J+1)
def actualOldNativeT0Lift432 (L J:ℕ)(u:ActualOldNativeT0Label432 L J):LiftVector:=
  fun k=>((u k).val:ℤ)-(actualOldNativeT0Radius432 L J:ℤ)
def actualOldNativeT0Root432 (L J:ℕ):ActualOldNativeT0Label432 L J:=
  fun _=>⟨actualOldNativeT0Radius432 L J,by omega⟩
theorem actualOldNativeT0RootLift432 (L J:ℕ):
    actualOldNativeT0Lift432 L J (actualOldNativeT0Root432 L J)=0:=by
  funext k;simp [actualOldNativeT0Lift432,actualOldNativeT0Root432]
theorem actualOldNativeT0LiftBounds432 (L J:ℕ)(u:ActualOldNativeT0Label432 L J)(k:Fin 4):
    |actualOldNativeT0Lift432 L J u k|≤(actualOldNativeT0Radius432 L J:ℤ):=by
  have h:=(u k).isLt
  unfold actualOldNativeT0Lift432
  apply abs_le.mpr
  omega
theorem actualOldNativeT0LiftInjective432 (L J:ℕ):
    Function.Injective (actualOldNativeT0Lift432 L J):=by
  intro u v h
  funext k;apply Fin.ext
  have he:=congrFun h k
  unfold actualOldNativeT0Lift432 at he
  omega
def actualOldNativeT0LabelOfLift432 (L J:ℕ)(z:LiftVector)
    (hz:∀k,|z k|≤(actualOldNativeT0Radius432 L J:ℤ)):ActualOldNativeT0Label432 L J:=
  fun k=>⟨(z k+(actualOldNativeT0Radius432 L J:ℤ)).toNat,by
    have h:=abs_le.mp (hz k);omega⟩
theorem actualOldNativeT0LabelOfLiftEq432 (L J:ℕ)(z:LiftVector)
    (hz:∀k,|z k|≤(actualOldNativeT0Radius432 L J:ℤ)):
    actualOldNativeT0Lift432 L J (actualOldNativeT0LabelOfLift432 L J z hz)=z:=by
  funext k
  unfold actualOldNativeT0Lift432 actualOldNativeT0LabelOfLift432
  have h:=abs_le.mp (hz k)
  change (↑((z k+(actualOldNativeT0Radius432 L J:ℤ)).toNat):ℤ)-_=z k
  rw [Int.toNat_of_nonneg (by omega)]
  omega
theorem actualOldNativeT0DrawBound432 (L J:ℕ)(d:ActualFirstVariableOffsetChoice L J)(k:Fin 4):
    |actualFirstVariableOffset L J d k|≤(actualOldNativeT0Radius432 L J:ℤ):=by
  have hs(j:Fin J):
      |((d j k).val:ℤ)-(((L-1)/2:ℕ):ℤ)|≤(L:ℤ):=by
    have hj:=(d j k).isLt
    apply abs_le.mpr
    omega
  unfold actualFirstVariableOffset
  calc
    _≤∑j:Fin J,|((d j k).val:ℤ)-(((L-1)/2:ℕ):ℤ)|:=Finset.abs_sum_le_sum_abs _ _
    _≤∑j:Fin J,(L:ℤ):=Finset.sum_le_sum fun j _=>hs j
    _=(J:ℤ)*(L:ℤ):=by simp [nsmul_eq_mul]
    _≤_:=by
      unfold actualOldNativeT0Radius432
      push_cast
      nlinarith [show 0≤(L:ℤ) by positivity]
def actualOldNativeT0Member432 (L J:ℕ)(d:ActualFirstVariableOffsetChoice L J):
    ActualOldNativeT0Label432 L J:=
  actualOldNativeT0LabelOfLift432 L J _ (actualOldNativeT0DrawBound432 L J d)
theorem actualOldNativeT0MemberLift432 (L J:ℕ)(d:ActualFirstVariableOffsetChoice L J):
    actualOldNativeT0Lift432 L J (actualOldNativeT0Member432 L J d)=actualFirstVariableOffset L J d:=
  actualOldNativeT0LabelOfLiftEq432 L J _ _
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
def actualOldNativeLiteralT0432 (L J:ℕ)(hNM:N.val=L*M.val)
    (order:Site M.val→FrameOrder)(z:Site M.val→FrameVec (ActualOldNativeT0Label432 L J)):
    ActualFirstSharedProtectedSiteTable432 N M L J (I:=ActualOldNativeT0Label432 L J) where
  periodFit:=hNM
  lift:=actualOldNativeT0Lift432 L J
  r0:=actualOldNativeT0Root432 L J
  member:=actualOldNativeT0Member432 L J
  rootLift:=actualOldNativeT0RootLift432 L J
  memberLift:=actualOldNativeT0MemberLift432 L J
  order:=order
  z:=z
theorem actualOldNativeLiteralT0Routes432 (L J:ℕ)(hNM:N.val=L*M.val)
    (order:Site M.val→FrameOrder)(z:Site M.val→FrameVec (ActualOldNativeT0Label432 L J)):
    let T:=actualOldNativeLiteralT0432 L J hNM order z
    let K:=8*actualOldNativeT0Radius432 L J
    (∀u,(canonicalRoute (T.lift u)).length≤K) ∧
    (∀u v o,(actualOrderedLiftRoute o (T.lift v-T.lift u)).length≤K) ∧
    (∀u o,(actualOrderedLiftRoute o (T.lift u)).length≤K):=by
  apply actualOldNativePatchAllRouteLength432 _ (actualOldNativeT0Radius432 L J) _ (le_refl _)
  intro u k
  have h:=actualOldNativeT0LiftBounds432 L J u k
  have h':=(abs_le.mp h)
  change (actualOldNativeT0Lift432 L J u k).natAbs≤actualOldNativeT0Radius432 L J
  omega
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldNativeLiteralT0432
#print axioms Step17Source.Occupied.HardTwo.actualOldNativeT0LiftInjective432
#print axioms Step17Source.Occupied.HardTwo.actualOldNativeT0LabelOfLiftEq432
#print axioms Step17Source.Occupied.HardTwo.actualOldNativeLiteralT0Routes432
