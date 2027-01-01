import ActualPhysicalFourierBoxScale432

/-! Exact literal actual ell Fourier coefficient: complex
coefficient, ordinary reality and normalized UnitAddTorus
coefficient are the SAME physical integral. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualPhysicalFlatSymbolEntry851
open Set MeasureTheory
open scoped BigOperators


theorem actualPhysicalTorusCharacter432 (p:ActualPhysicalClosedMomentum432)(z:LiftVector):
    UnitAddTorus.mFourier z (actualPhysicalTorusProject432 p)=
      Complex.exp (Complex.I*(dotLift p.val z:ℂ)):=by
  unfold UnitAddTorus.mFourier
  change (∏ i:Fin 4,fourier (z i) ((p.val i/(2*Real.pi):ℝ):UnitAddCircle))=_
  simp only [fourier_coe_apply,UnitAddCircle,Complex.ofReal_one,div_one]
  rw [←Complex.exp_sum]
  congr 1
  unfold dotLift
  push_cast
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  field_simp [Real.pi_ne_zero] <;> ring

theorem actualPhysicalTorusCharacterNeg432 (p:ActualPhysicalClosedMomentum432)(z:LiftVector):
    UnitAddTorus.mFourier (-z) (actualPhysicalTorusProject432 p)=
      Complex.exp (-Complex.I*(dotLift p.val z:ℂ)):=by
  rw [actualPhysicalTorusCharacter432]
  congr 1
  unfold dotLift
  push_cast
  simp only [Pi.neg_apply,Int.cast_neg,mul_neg,Finset.sum_neg_distrib]
  ring


end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualPhysicalTorusCharacter432
