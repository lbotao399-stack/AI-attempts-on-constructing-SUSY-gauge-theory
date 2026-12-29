import XuGap.ActualPrimaryBareFiber
import XuGap.ActualPresectorGradeCenter
import XuGap.ActualPresectorPushFixed

/-! Recover the actual grading before selecting any component. The proof
of the atom identity uses the central spin calculation of
ActualPrimarySelectedFiber.centralAtom without selected irreducibility. -/
noncomputable section
open Set
namespace XuGap.NativeSchwartz
set_option maxHeartbeats 2400000

variable {H W G : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [AddCommGroup W] [Module ℂ W] [Group G] [TopologicalSpace G]
    {S : JointSpectrum H} {F : ContinuumFields S.resolution (Bool × W)}
    {T : ActualOriginalPoincareFiber (L := G) S}
    {a : G →* Module.End ℂ W} {z : G} (h : ActualPrimaryBareFiber F T a z)
    (hd : Dense (↑(F.generated.map S.resolution.smooth.subtype) : Set H))

include h hd in
theorem before_grade :
    F.grade.sign = (T.W z : H →L[ℂ] H) ∧ ∀ x, Commute F.grade.sign (S.U x) := by
  have hc (i : Bool × W) (f : SpaceTest) (hf : HasCompactSupport (⇑f : Momentum → ℂ))
      (v : S.resolution.smooth) :
      (T.action.motion z).W ((F.smear i f).act v:H) =
        if F.parity i then -((F.smear i f).act (T.action.transform z v):H)
        else ((F.smear i f).act (T.action.transform z v):H) := by
    have e := congrArg (fun w : S.resolution.smooth => (w:H)) (h.transformAtom z i f hf v)
    change (T.action.motion z).W ((F.smear i f).act v:H) =
      ((F.smear (i.1,a z i.2) (actualShapePush (T.action.position z) f)).act
        (T.action.transform z v):H) at e
    rw [e,actualPresectorPushFixed_fromSample F T.action z h.centralPosition (i.1,a z i.2) f hf,
      h.centralSmear i f hf]
    cases F.parity i <;> rfl
  exact ⟨ContinuousLinearMap.ext (actualPresectorGrade_center F T.action z (h.fixedLorentz z) hc hd),
    actualPresectorGrade_move F T.action z (h.fixedLorentz z) hc hd h.centralPosition⟩

#print axioms XuGap.NativeSchwartz.before_grade
end XuGap.NativeSchwartz
