import ActualOldNativeDivSeam432
import ActualHistoryExteriorLiftAnalyticClosure432
import ActualHistoryTensorExteriorLift432

/-! Literal exterior and tensor lift local seam inheritance.
Each descending evaluation uses its same physical zero-coordinate
read, and true removable division preserves the seam. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked
open scoped BigOperators

def ActualOldNativeExteriorSeam432(u:HistExteriorSymbol)(w:ℝ):Prop:=
  ∀I,ActualPhysicalScalarLocalSeam432 (fun p=>u p I) w

theorem actualOldNativeExteriorEvalSeam432(u:HistExteriorSymbol)(w:ℝ)(hw:0<w)(hwπ:w<Real.pi)
    (hS:ActualOldNativeExteriorSeam432 u w)(a:Fin 4):
    ActualOldNativeExteriorSeam432 (fun p J=>u (Function.update p a 0) J) w:=by
  have hDom:=actualHistoryExteriorPhysicalBoxDomain432 w hw hwπ
  intro I p axis hp hq
  dsimp only
  by_cases ha:a=axis
  · subst axis;rw [actualOldNativeUpdateTranslateSameZero432]
  · have he:=actualOldNativeUpdateTranslateOther432 p a axis ha (0:ℂ)
    rw [he]
    exact hS I _ axis (hDom.evaluation p hp a) (he ▸ hDom.evaluation _ hq a)

theorem actualOldNativeExteriorCoordinatePeriod432(ε:ℤ)(p:HistMomentum)(d:ActualHistoryIntShift432)(a:Fin 4):
    Complex.exp ((ε:ℂ)*Complex.I*actualHistoryMomentumTranslate432 p d a)-1=
      Complex.exp ((ε:ℂ)*Complex.I*p a)-1:=by
  have he:Complex.I*((ε:ℂ)*actualHistoryMomentumTranslate432 p d a)=
      Complex.I*((ε:ℂ)*p a+(2*Real.pi:ℂ)*((ε*d a:ℤ):ℂ)):=by
    unfold actualHistoryMomentumTranslate432
    push_cast
    ring
  rw [show (ε:ℂ)*Complex.I*actualHistoryMomentumTranslate432 p d a=
    Complex.I*((ε:ℂ)*actualHistoryMomentumTranslate432 p d a) by ring,he,actualHistoryExpIntegerPeriod432]
  congr 2
  ring

theorem actualOldNativeExteriorContractSeam432(ε:ℤ)(d:ℕ)(u:HistExteriorSymbol)(w:ℝ)
    (hS:ActualOldNativeExteriorSeam432 u w):
    ActualOldNativeExteriorSeam432 (histExteriorContract ε d u) w:=by
  intro J p axis hp hq
  unfold histExteriorContract
  apply Finset.sum_congr rfl
  intro a _
  have hu:=hS (insert a J) p axis hp hq
  dsimp only at hu
  rw [actualOldNativeExteriorCoordinatePeriod432,hu]

theorem actualOldNativeExteriorLiftSeam432(ε:ℤ)(hε:ε=1∨ε= -1)(d:ℕ)(u:HistExteriorSymbol)
    (w:ℝ)(hw:0<w)(hwπ:w<Real.pi)
    (hA:ActualHistExteriorAnalytic432 (actualHistoryComplexBox432 w) u)(hS:ActualOldNativeExteriorSeam432 u w):
    ActualOldNativeExteriorSeam432 (histExteriorLift ε d u) w:=by
  have hDom:=actualHistoryExteriorPhysicalBoxDomain432 w hw hwπ
  induction d generalizing u with
  | zero=>intro I p axis hp hq;rfl
  | succ d ih=>
    by_cases hd:d<4
    · let a:Fin 4:=⟨d,hd⟩
      let u0:HistExteriorSymbol:=fun p J=>u (Function.update p a 0) J
      let v0:=histExteriorLift ε d u0
      have hu0A:ActualHistExteriorAnalytic432 (actualHistoryComplexBox432 w) u0:=
        actualHistoryExteriorEvalAnalytic432 _ hDom u hA a
      have hu0S:ActualOldNativeExteriorSeam432 u0 w:=
        actualOldNativeExteriorEvalSeam432 u w hw hwπ hS a
      have hv0S:ActualOldNativeExteriorSeam432 v0 w:=ih u0 hu0A hu0S
      have hv0A:=actualHistoryExteriorLiftAnalytic432 ε hε _ hDom d u0 hu0A
      have hcA:=actualHistoryExteriorContractAnalytic432 ε d _ v0 hv0A
      have hcS:=actualOldNativeExteriorContractSeam432 ε d v0 w hv0S
      intro I p axis hp hq
      rw [histExteriorLift,dif_pos hd]
      change (if a∈I then (-1:ℂ)^(I.erase a).card*histAnalyticDiv ε a
        (fun q=>u q (I.erase a)-histExteriorContract ε d v0 q (I.erase a))
        (actualHistoryMomentumTranslate432 p (Pi.single axis 1))
        else v0 (actualHistoryMomentumTranslate432 p (Pi.single axis 1)) I)=
        (if a∈I then (-1:ℂ)^(I.erase a).card*histAnalyticDiv ε a
          (fun q=>u q (I.erase a)-histExteriorContract ε d v0 q (I.erase a)) p else v0 p I)
      by_cases h:a∈I
      · rw [if_pos h,if_pos h]
        let f:=fun q=>u q (I.erase a)-histExteriorContract ε d v0 q (I.erase a)
        have hfA:AnalyticOnNhd ℂ f (actualHistoryComplexBox432 w):=fun q hq=>
          (hA _ q hq).sub (hcA _ q hq)
        have hfS:ActualPhysicalScalarLocalSeam432 f w:=by
          intro q ax hqp hqq
          unfold f
          have h1:=hS (I.erase a) q ax hqp hqq
          have h2:=hcS (I.erase a) q ax hqp hqq
          dsimp only at h1 h2
          rw [h1,h2]
        exact congrArg (fun z:ℂ=>(-1:ℂ)^(I.erase a).card*z)
          (actualOldNativeDivSeam432 ε hε f a w hw hwπ hfA hfS p axis hp hq)
      · rw [if_neg h,if_neg h]
        exact hv0S I p axis hp hq
    · intro I p axis hp hq
      simp [histExteriorLift,hd]

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldNativeExteriorLiftSeam432
