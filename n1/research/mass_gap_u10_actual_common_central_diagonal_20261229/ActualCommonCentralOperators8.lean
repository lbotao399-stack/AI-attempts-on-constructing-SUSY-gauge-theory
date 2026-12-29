import XuGap.ActualCommonCentralCutCharges
import XuGap.ActualOperators8Catalogue
noncomputable section
open Set
namespace XuGap
variable {H ι:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {S:JointSpectrum H} {F:ContinuumFields S.resolution ι}

theorem actualLocalChargeAction_ofLabel (Q:Module.End ℂ S.resolution.smooth) (k:ι→ι)
    (h:∀ i (f:SpaceTest),HasCompactSupport (⇑f:Momentum→ℂ)→
      gradedDiff Q (F.smear i f).act (F.parity i)=(F.smear (k i) f).act):
    ActualLocalChargeAction F Q:=by
  classical
  intro A
  let b:ActualGroundAtom F:=⟨k A.i,A.f,A.compact⟩
  refine ⟨Finsupp.single [b] 1,?_⟩
  intro v
  have hh:=congrArg (fun T:Module.End ℂ S.resolution.smooth=>T v) (h A.i A.f A.compact)
  change Q ((F.smear A.i A.f).act v)=_
  rw [Finsupp.sum_single_index (by simp),one_smul,actualGroundAtomAct_cons,actualGroundAtomAct_nil,Module.End.mul_apply]
  change Q ((F.smear A.i A.f).act v)=
    (F.smear (k A.i) A.f).act v+
      (if F.parity A.i then -((F.smear A.i A.f).act (Q v)) else (F.smear A.i A.f).act (Q v))
  cases hp:F.parity A.i
  · simp [gradedDiff,oddDiff,hp,LinearMap.sub_apply,Module.End.mul_apply] at hh
    simp only [Bool.false_eq_true,if_false]
    exact sub_eq_iff_eq_add.mp hh
  · simp [gradedDiff,hp,LinearMap.add_apply,Module.End.mul_apply] at hh
    simp only [if_true]
    exact eq_add_neg_of_add_eq hh

theorem actualLocalChargeAction_Q (K:ActualOperators8Labels F) (i:Fin 2):
    ActualLocalChargeAction F (F.susy.Q i):=
  actualLocalChargeAction_ofLabel (F.susy.Q i) (K.qLabel i) (K.qIdentity i)

theorem actualLocalChargeAction_bar (K:ActualOperators8Labels F) (i:Fin 2):
    ActualLocalChargeAction F (F.susy.bar i):=
  actualLocalChargeAction_ofLabel (F.susy.bar i) (K.barLabel i) (K.barIdentity i)

#print axioms XuGap.actualLocalChargeAction_ofLabel
#print axioms XuGap.actualLocalChargeAction_Q
#print axioms XuGap.actualLocalChargeAction_bar
end XuGap
