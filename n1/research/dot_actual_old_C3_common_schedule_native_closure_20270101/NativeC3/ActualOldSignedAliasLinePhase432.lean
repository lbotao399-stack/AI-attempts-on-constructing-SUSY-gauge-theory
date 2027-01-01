import ActualOldSignedRegularMetric432
import ActualOrdinaryDualAliasExteriorFilter432

/-! Actual ordinary centered alias signed line phase; no division by
q at harmonic, and true L−1 endpoint predecessor from length L line. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped BigOperators Matrix

theorem actualOldLineReversePhase432 (L:ℕ)(p:HistMomentum)(i:Fin 4):
    histLine L (-p) i=Complex.exp (-Complex.I*((L-1:ℕ):ℂ)*p i)*histLine L p i:=by
  unfold histLine
  let E:Equiv.Perm (Fin L):=⟨Fin.rev,Fin.rev,Fin.rev_rev,Fin.rev_rev⟩
  rw [←Equiv.sum_comp E (fun j:Fin L=>Complex.exp (Complex.I*(j.val:ℂ)*(-p) i)),Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  change Complex.exp (Complex.I*((j.rev).val:ℂ)*(-p) i)=_
  rw [←Complex.exp_add]
  congr 1
  have hj:((j.rev).val:ℂ)=((L-1:ℕ):ℂ)-(j.val:ℂ):=by
    rw [Fin.val_rev]
    have h:(L-(j.val+1):ℕ)=(L-1:ℕ)-j.val:=by omega
    rw [h,Nat.cast_sub (by have hj:=j.isLt;omega)]
  rw [hj]
  simp only [Pi.neg_apply]
  ring

theorem actualOldAliasExpEndpoint432 (step:ActualOrdinaryHistoryStep)(p:HistMomentum)
    (l:HistAlias step.L)(i:Fin 4):
    Complex.exp (-Complex.I*(step.L:ℂ)*histAliasMomentum step.L p l i)=Complex.exp (-Complex.I*p i):=by
  let d:ActualHistoryIntShift432:=fun j=>-(((l j).val:ℤ)-(((step.L-1)/2:ℕ):ℤ))
  have h:(-(step.L:ℂ)*histAliasMomentum step.L p l i)=(actualHistoryMomentumTranslate432 (-p) d) i:=by
    unfold histAliasMomentum actualHistoryMomentumTranslate432 d
    simp only [Pi.neg_apply,Int.cast_neg,Int.cast_sub,Int.cast_natCast]
    have hL:(step.L:ℂ)≠0:=by exact_mod_cast step.hL.ne'
    field_simp [hL]
    ring
  have he:=actualHistQPeriod432 (-p) d i
  unfold histQ at he
  have he':Complex.exp (Complex.I*(actualHistoryMomentumTranslate432 (-p) d i))=
      Complex.exp (Complex.I*(-p) i):=by linear_combination he
  calc
    _=Complex.exp (Complex.I*(actualHistoryMomentumTranslate432 (-p) d i)):=by
      congr 1
      rw [←h]
      ring
    _=Complex.exp (Complex.I*(-p) i):=he'
    _=_:=by simp [Pi.neg_apply,mul_neg,neg_mul]

theorem actualOldSignedAliasLinePhase432 (step:ActualOrdinaryHistoryStep)
    (σ:HistSignedCoord)(p:HistMomentum)(l:HistAlias step.L)(i:Fin 4):
    let k:=histAliasMomentum step.L p l
    histLine step.L (histSignedMomentum σ k) (σ.1 i)*actualHistAxisPhase432 σ k i=
      actualHistAxisPhase432 σ p i*histLine step.L k i:=by
  let k:=histAliasMomentum step.L p l
  have hline:histLine step.L (histSignedMomentum σ k) (σ.1 i)=
      if σ.2 i then histLine step.L (-k) i else histLine step.L k i:=by
    unfold histLine
    simp only [histSignedMomentum,Equiv.symm_apply_apply,histAxisSign]
    by_cases h:σ.2 i <;> simp [h]
  change histLine step.L (histSignedMomentum σ k) (σ.1 i)*actualHistAxisPhase432 σ k i=
      actualHistAxisPhase432 σ p i*histLine step.L k i
  rw [hline]
  unfold actualHistAxisPhase432 histAxisSign
  by_cases h:σ.2 i
  · simp only [h,if_true]
    rw [actualOldLineReversePhase432]
    calc
      _= -Complex.exp (-Complex.I*((step.L-1:ℕ):ℂ)*k i+-Complex.I*k i)*histLine step.L k i:=by
        rw [Complex.exp_add];ring
      _= -Complex.exp (-Complex.I*(step.L:ℂ)*k i)*histLine step.L k i:=by
        congr 2
        rw [Nat.cast_sub (by have hL:=step.hL;omega),Nat.cast_one]
        ring
      _=_:=by rw [actualOldAliasExpEndpoint432];ring
  · simp [h]

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldSignedAliasLinePhase432
