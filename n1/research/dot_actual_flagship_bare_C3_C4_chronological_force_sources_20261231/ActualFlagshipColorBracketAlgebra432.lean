import ActualFlagshipColorBracketDotZero432

/-! Real iPauli bracket in the literal color basis. This exact
finite formula pays the linearity and antisymmetry of every
ordered physical path polar mixed strike. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeAdmissionU01
  XuGap.ActualNativeSignedRootedPredictor851
open scoped BigOperators Matrix

theorem actualFlagshipColorBracketExplicit432
    (u v:Fin 3→ℝ)(c:Fin 3):
    actualOrdinaryColorBracket u v c=
      if c=0 then -2*(u 1*v 2-u 2*v 1)
      else if c=1 then -2*(u 2*v 0-u 0*v 2)
      else -2*(u 0*v 1-u 1*v 0):=by
  fin_cases c <;>
    simp [actualOrdinaryColorBracket,actualOrdinaryPredictorLieRead,
      actualFrameLie,colorBasis,traceReal,Matrix.trace,Matrix.mul_apply,
      Matrix.sub_apply,Matrix.smul_apply,Fin.sum_univ_three,Fin.sum_univ_two,
      smul_eq_mul] <;> ring

theorem actualFlagshipColorBracketAddLeft432 (u v w:Fin 3→ℝ)(c:Fin 3):
    actualOrdinaryColorBracket (u+v) w c=
      actualOrdinaryColorBracket u w c+actualOrdinaryColorBracket v w c:=by
  simp only [actualFlagshipColorBracketExplicit432,Pi.add_apply]
  split <;> try split <;> ring

theorem actualFlagshipColorBracketAddRight432 (u v w:Fin 3→ℝ)(c:Fin 3):
    actualOrdinaryColorBracket u (v+w) c=
      actualOrdinaryColorBracket u v c+actualOrdinaryColorBracket u w c:=by
  simp only [actualFlagshipColorBracketExplicit432,Pi.add_apply]
  split <;> try split <;> ring

theorem actualFlagshipColorBracketNegLeft432 (u v:Fin 3→ℝ)(c:Fin 3):
    actualOrdinaryColorBracket (-u) v c= -actualOrdinaryColorBracket u v c:=by
  simp only [actualFlagshipColorBracketExplicit432,Pi.neg_apply]
  split <;> try split <;> ring

theorem actualFlagshipColorBracketNegRight432 (u v:Fin 3→ℝ)(c:Fin 3):
    actualOrdinaryColorBracket u (-v) c= -actualOrdinaryColorBracket u v c:=by
  simp only [actualFlagshipColorBracketExplicit432,Pi.neg_apply]
  split <;> try split <;> ring

theorem actualFlagshipColorBracketSwap432 (u v:Fin 3→ℝ)(c:Fin 3):
    actualOrdinaryColorBracket u v c= -actualOrdinaryColorBracket v u c:=by
  simp only [actualFlagshipColorBracketExplicit432]
  split <;> try split <;> ring

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualFlagshipColorBracketExplicit432
