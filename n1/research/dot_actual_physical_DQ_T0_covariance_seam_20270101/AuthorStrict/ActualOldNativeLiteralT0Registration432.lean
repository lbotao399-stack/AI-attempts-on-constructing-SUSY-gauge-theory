import ActualOldNativeLiteralCenteredT0432
import ActualOldNativeWaveEndpointCore432

/-! Registration of the literal centered roster. The label equivalence requires
the existing original table's lift to be injective, to lie in the complete
centered box, and to cover that entire box. This is not implied merely by
its offset membership property. Physical period fit is separately required. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
 XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualFrameCompletedProjector851
 XuGap.ActualGeneratedSeedGeometry851
open scoped BigOperators

variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable (L J:ℕ)

theorem actualOldNativeT0PhysicalSiteInjective432 (x:Site N.val)
    (hPeriod:2*(actualOldNativeT0Radius432 L J)<N.val):
    Function.Injective (fun u:(ActualOldNativeT0Label432 L J)=>endSigned x (canonicalRoute ((actualOldNativeT0Lift432 L J) u))) :=by
  intro u v h
  apply actualOldNativeT0LiftInjective432 L J
  funext k
  have he:=congrArg toNativeSite h
  rw [actualOldNativeCanonicalEndpoint432,actualOldNativeCanonicalEndpoint432] at he
  have hh:(((actualOldNativeT0Lift432 L J) u k:ZMod N.val))=((actualOldNativeT0Lift432 L J) v k:ZMod N.val):=add_left_cancel (congrFun he k)
  have hd:=(ZMod.intCast_eq_intCast_iff_dvd_sub ((actualOldNativeT0Lift432 L J) u k) ((actualOldNativeT0Lift432 L J) v k) N.val).mp hh
  have hN:(2*(actualOldNativeT0Radius432 L J):ℤ)<N.val:=by exact_mod_cast hPeriod
  have hB:|(actualOldNativeT0Lift432 L J) v k-(actualOldNativeT0Lift432 L J) u k|<(N.val:ℤ):=by
    have hx:=abs_le.mp (actualOldNativeT0LiftBounds432 L J u k)
    have hy:=abs_le.mp (actualOldNativeT0LiftBounds432 L J v k)
    exact abs_lt.mpr (by omega)
  have hz:=Int.eq_zero_of_abs_lt_dvd hd hB
  omega

variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable (T:ActualFirstSharedProtectedSiteTable432 N M L J (I:=I))
variable (hInj:Function.Injective T.lift)
variable (hBound:∀u k,|T.lift u k|≤((actualOldNativeT0Radius432 L J):ℤ))
variable (hCover:∀z:LiftVector,(∀k,|z k|≤((actualOldNativeT0Radius432 L J):ℤ))→∃u,T.lift u=z)

include hInj hBound hCover
def actualOldNativeT0ExistingLabelEquiv432 : I ≃ (ActualOldNativeT0Label432 L J) :=
  Equiv.ofBijective (fun u=>actualOldNativeT0LabelOfLift432 L J (T.lift u) (hBound u)) (by
    constructor
    · intro u v h
      apply hInj
      have h':=congrArg (actualOldNativeT0Lift432 L J) h
      simpa only [actualOldNativeT0LabelOfLiftEq432] using h'
    · intro v
      obtain ⟨u,hu⟩:=hCover ((actualOldNativeT0Lift432 L J) v) (actualOldNativeT0LiftBounds432 L J v)
      refine ⟨u,actualOldNativeT0LiftInjective432 L J ?_⟩
      rw [actualOldNativeT0LabelOfLiftEq432]
      exact hu)

theorem actualOldNativeT0ExistingLabelLift432(u:I):
    (actualOldNativeT0Lift432 L J) ((actualOldNativeT0ExistingLabelEquiv432 L J T hInj hBound hCover).toFun u)=T.lift u:=
  actualOldNativeT0LabelOfLiftEq432 L J (T.lift u) (hBound u)

theorem actualOldNativeT0ExistingLabelRoot432:
    (actualOldNativeT0ExistingLabelEquiv432 L J T hInj hBound hCover).toFun T.r0=actualOldNativeT0Root432 L J:=by
  apply actualOldNativeT0LiftInjective432 L J
  exact (actualOldNativeT0ExistingLabelLift432 L J T hInj hBound hCover T.r0).trans (T.rootLift.trans (actualOldNativeT0RootLift432 L J).symm)

theorem actualOldNativeT0ExistingLabelMember432(d:ActualFirstVariableOffsetChoice L J):
    (actualOldNativeT0ExistingLabelEquiv432 L J T hInj hBound hCover).toFun (T.member d)=actualOldNativeT0Member432 L J d:=by
  apply actualOldNativeT0LiftInjective432 L J
  exact (actualOldNativeT0ExistingLabelLift432 L J T hInj hBound hCover (T.member d)).trans ((T.memberLift d).trans (actualOldNativeT0MemberLift432 L J d).symm)

/-- Relabel the *same* original chosen frame coordinate vector, and do not
resample or minimize again. The member and root commute by the two
preceding theorems. -/
def actualOldNativeT0RelabelFrame432(y:Site M.val):FrameVec (ActualOldNativeT0Label432 L J):=
  fun i=>T.z y ((actualOldNativeT0ExistingLabelEquiv432 L J T hInj hBound hCover).symm i.1,i.2)

theorem actualOldNativeT0RelabelFrameEq432(y:Site M.val)(u:I)(c:Fin 3):
    actualOldNativeT0RelabelFrame432 L J T hInj hBound hCover y
      ((actualOldNativeT0ExistingLabelEquiv432 L J T hInj hBound hCover).toFun u,c)=T.z y (u,c):=by
  simp [actualOldNativeT0RelabelFrame432]

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldNativeT0PhysicalSiteInjective432
#print axioms Step17Source.Occupied.HardTwo.actualOldNativeT0ExistingLabelEquiv432
#print axioms Step17Source.Occupied.HardTwo.actualOldNativeT0ExistingLabelRoot432
#print axioms Step17Source.Occupied.HardTwo.actualOldNativeT0ExistingLabelMember432
#print axioms Step17Source.Occupied.HardTwo.actualOldNativeT0RelabelFrameEq432

#print axioms Step17Source.Occupied.HardTwo.actualOldNativeT0ExistingLabelLift432
