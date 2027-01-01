import ActualOldOrdinarySmoothEndL2Split432
/-! Actual fine difference analytic/seam properties follow from the
same actual cell symbol: its integer parent carry phase is entire
and 2π periodic, not a second contour callback. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open Set Complex
open scoped BigOperators
set_option maxHeartbeats 1000000

theorem actualOldOrdinaryFineCarryPhaseSeam432(w:ℤ)(μ i:Fin 4)(p:HistMomentum):
    Complex.exp (Complex.I*(actualHistoryMomentumTranslate432 p (Pi.single i 1)) μ*(w:ℂ))=
      Complex.exp (Complex.I*p μ*(w:ℂ)):=by
  by_cases h:μ=i
  · subst μ
    unfold actualHistoryMomentumTranslate432
    simp only [Pi.single_eq_same,Int.cast_one,mul_one]
    rw [show Complex.I*(p i+2*Real.pi)*(w:ℂ)=
      Complex.I*p i*(w:ℂ)+(w:ℂ)*(2*Real.pi*Complex.I) by ring,Complex.exp_add,
      Complex.exp_int_mul_two_pi_mul_I,mul_one]
  · simp [actualHistoryMomentumTranslate432,Pi.single_eq_of_ne h]

theorem actualOldOrdinaryFineDifferenceSeam432(L:ℕ)(hL:0<L)
    (F:HistMomentum→HistAlias L→Fin 4→ℂ)(r:ActualOldOrdinaryFineCell432 L)(μ:Fin 4)(w:ℝ)
    (hA:∀r,DifferentiableOn ℂ (actualOldOrdinaryEndAliasSymbol432 L F r) (actualHistoryComplexBox432 w))
    (hS:∀r,ActualPhysicalScalarLocalSeam432 (actualOldOrdinaryEndAliasSymbol432 L F r) w):
    DifferentiableOn ℂ (actualOldOrdinaryEndAliasDifferenceSymbol432 L hL F r μ)
      (actualHistoryComplexBox432 w) ∧
    ActualPhysicalScalarLocalSeam432 (actualOldOrdinaryEndAliasDifferenceSymbol432 L hL F r μ) w:=by
  constructor
  · unfold actualOldOrdinaryEndAliasDifferenceSymbol432
    have he:Differentiable ℂ (fun p:HistMomentum=>Complex.exp
      (Complex.I*p μ*(actualOldOrdinaryFineForwardCarry432 L r.1 μ:ℂ))):=by fun_prop
    exact (he.differentiableOn.mul (hA _)).sub (hA _)
  · intro p i hp hq
    unfold actualOldOrdinaryEndAliasDifferenceSymbol432
    rw [actualOldOrdinaryFineCarryPhaseSeam432,
      hS _ p i hp hq,hS _ p i hp hq]
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryFineCarryPhaseSeam432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryFineDifferenceSeam432
