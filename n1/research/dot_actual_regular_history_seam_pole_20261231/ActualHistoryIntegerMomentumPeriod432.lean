import ActualRegularHistoryPoleSeamAlgebra432

/-! Actual finite gauge box and straight line symbols are periodic
under true integer 2π shifts, including complex momenta. The
centered finite box uses literal integer n-c, valid any L>0.
No assumption odd width hidden in the integer phase proof. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped BigOperators

abbrev ActualHistoryIntShift432:=Fin 4→ℤ

def actualHistoryMomentumTranslate432 (p:HistMomentum)(d:ActualHistoryIntShift432):HistMomentum:=
  fun i=>p i+(2*Real.pi:ℂ)*(d i:ℂ)

theorem actualHistoryExpIntegerPeriod432 (a:ℂ)(d:ℤ):
    Complex.exp (Complex.I*(a+(2*Real.pi:ℂ)*(d:ℂ)))=
      Complex.exp (Complex.I*a):=by
  rw [show Complex.I*(a+(2*Real.pi:ℂ)*(d:ℂ))=
    Complex.I*a+(d:ℂ)*((2*Real.pi:ℂ)*Complex.I) by ring,
    Complex.exp_add,Complex.exp_int_mul,Complex.exp_two_pi_mul_I,one_zpow,mul_one]

theorem actualHistoryNegTranslate432 (p:HistMomentum)(d:ActualHistoryIntShift432):
    -(actualHistoryMomentumTranslate432 p d)=actualHistoryMomentumTranslate432 (-p) (-d):=by
  funext i
  simp [actualHistoryMomentumTranslate432,Pi.neg_apply]
  ring

theorem actualHistQPeriod432 (p:HistMomentum)(d:ActualHistoryIntShift432)(i:Fin 4):
    histQ (actualHistoryMomentumTranslate432 p d) i=histQ p i:=by
  simp [histQ,actualHistoryMomentumTranslate432,actualHistoryExpIntegerPeriod432]

theorem actualHistQStarPeriod432 (p:HistMomentum)(d:ActualHistoryIntShift432)(i:Fin 4):
    histQstar (actualHistoryMomentumTranslate432 p d) i=histQstar p i:=by
  simp [histQstar,actualHistoryNegTranslate432,actualHistQPeriod432]

theorem actualHistDeltaPeriod432 (p:HistMomentum)(d:ActualHistoryIntShift432):
    histDelta (actualHistoryMomentumTranslate432 p d)=histDelta p:=by
  simp [histDelta,actualHistQPeriod432,actualHistQStarPeriod432]

theorem actualHistLinePeriod432 (L:ℕ)(p:HistMomentum)(d:ActualHistoryIntShift432)(i:Fin 4):
    histLine L (actualHistoryMomentumTranslate432 p d) i=histLine L p i:=by
  unfold histLine
  apply Finset.sum_congr rfl
  intro j _
  have hphase:(j.val:ℂ)*actualHistoryMomentumTranslate432 p d i=
    (j.val:ℂ)*p i+(2*Real.pi:ℂ)*((j.val:ℤ)*d i:ℤ):=by
    simp [actualHistoryMomentumTranslate432]
    push_cast
    ring
  simp_rw [mul_assoc Complex.I]
  rw [hphase,actualHistoryExpIntegerPeriod432]

theorem actualHistBoxPeriod432 (L:ℕ)(p:HistMomentum)(d:ActualHistoryIntShift432):
    histBox L (actualHistoryMomentumTranslate432 p d)=histBox L p:=by
  unfold histBox
  apply Finset.prod_congr rfl
  intro i _
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  let a:ℤ:=(j.val:ℤ)-(((L-1)/2:ℕ):ℤ)
  have ha:(a:ℂ)=(j.val:ℂ)-(((L-1)/2:ℕ):ℂ):=by dsimp [a]; push_cast; rfl
  have hphase:(a:ℂ)*actualHistoryMomentumTranslate432 p d i=
    (a:ℂ)*p i+(2*Real.pi:ℂ)*(a*d i:ℤ):=by
    simp [actualHistoryMomentumTranslate432]
    push_cast
    ring
  simp_rw [←ha,mul_assoc Complex.I]
  rw [hphase,actualHistoryExpIntegerPeriod432]

theorem actualHistFilterPeriod432 (L J:ℕ)(p:HistMomentum)
    (d:ActualHistoryIntShift432)(i:Fin 4):
    histFilter L J (actualHistoryMomentumTranslate432 p d) i=histFilter L J p i:=by
  simp [histFilter,actualHistBoxPeriod432,actualHistLinePeriod432]

theorem actualHistFilterStarPeriod432 (L J:ℕ)(p:HistMomentum)
    (d:ActualHistoryIntShift432)(i:Fin 4):
    histFilterStar L J (actualHistoryMomentumTranslate432 p d) i=histFilterStar L J p i:=by
  simp [histFilterStar,actualHistoryNegTranslate432,actualHistFilterPeriod432]

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualHistFilterPeriod432
#print axioms Step17Source.Occupied.HardTwo.actualHistFilterStarPeriod432
