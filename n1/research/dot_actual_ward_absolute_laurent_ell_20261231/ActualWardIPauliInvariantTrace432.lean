import Paper.Step01
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.FinCases

noncomputable section
namespace Step17Source.Occupied.Marked
open Matrix
open scoped BigOperators Matrix

/-- Literal actual author gauge-color iPauli basis, not spin J. -/
def actualWardIPauli432 (a:Fin 3):Matrix (Fin 2) (Fin 2) ℂ:=
  Complex.I • Paper.pauli a

def actualWardColorEpsilon432 (a b c:Fin 3):ℂ:=
  if a=b ∨ a=c ∨ b=c then 0
  else if (a=0 ∧ b=1) ∨ (a=1 ∧ b=2) ∨ (a=2 ∧ b=0) then 1 else -1

/-- Direct actual Pauli trace realizes the invariant delta tensor.
Sign is for true iPauli, not paper spin charge form. -/
theorem actualWardIPauliTraceTwo432 (a b:Fin 3):
    -(1/2:ℂ)*Matrix.trace (actualWardIPauli432 a*actualWardIPauli432 b)=
      if a=b then 1 else 0:=by
  fin_cases a <;> fin_cases b <;>
    simp [actualWardIPauli432,Paper.pauli,Matrix.trace,Matrix.mul_apply,
      Fin.sum_univ_two,Matrix.smul_apply,smul_eq_mul] <;>
    ring_nf <;> simp <;> ring

/-- Direct actual Pauli trace realizes positive epsilon:
iσ0 iσ1 iσ2=1, so no unexplained phase. -/
theorem actualWardIPauliTraceThree432 (a b c:Fin 3):
    (1/2:ℂ)*Matrix.trace (actualWardIPauli432 a*actualWardIPauli432 b*
      actualWardIPauli432 c)=actualWardColorEpsilon432 a b c:=by
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    simp [actualWardColorEpsilon432,actualWardIPauli432,Paper.pauli,
      Matrix.trace,Matrix.mul_apply,Fin.sum_univ_two,Matrix.smul_apply,smul_eq_mul] <;>
    ring_nf <;> simp <;> ring

def actualWardColorConj432 (g:Paper.SU2)(A:Matrix (Fin 2) (Fin 2) ℂ):
    Matrix (Fin 2) (Fin 2) ℂ:=
  g.val*A*star g.val

theorem actualWardColorConjMul432 (g:Paper.SU2)
    (A B:Matrix (Fin 2) (Fin 2) ℂ):
    actualWardColorConj432 g A*actualWardColorConj432 g B=
      actualWardColorConj432 g (A*B):=by
  have h:star g.val*g.val=1:=
    Matrix.mem_unitaryGroup_iff'.mp (Matrix.mem_specialUnitaryGroup_iff.mp g.property).1
  unfold actualWardColorConj432
  calc
    _=g.val*A*(star g.val*g.val)*B*star g.val:=by noncomm_ring
    _=g.val*(A*B)*star g.val:=by rw [h]; noncomm_ring

theorem actualWardColorConjTrace432 (g:Paper.SU2)
    (A:Matrix (Fin 2) (Fin 2) ℂ):
    Matrix.trace (actualWardColorConj432 g A)=Matrix.trace A:=by
  have h:star g.val*g.val=1:=
    Matrix.mem_unitaryGroup_iff'.mp (Matrix.mem_specialUnitaryGroup_iff.mp g.property).1
  unfold actualWardColorConj432
  rw [Matrix.trace_mul_comm,←mul_assoc,h,one_mul]

/-- Actual invariant scalar tensor trace realization: common
root conjugation preserves the full ordered three-color trace.
The four-color delta pairings use products of two such traces. -/
theorem actualWardColorConjTraceTwo432 (g:Paper.SU2)
    (A B:Matrix (Fin 2) (Fin 2) ℂ):
    Matrix.trace (actualWardColorConj432 g A*actualWardColorConj432 g B)=
      Matrix.trace (A*B):=by
  rw [actualWardColorConjMul432,actualWardColorConjTrace432]

theorem actualWardColorConjTraceThree432 (g:Paper.SU2)
    (A B C:Matrix (Fin 2) (Fin 2) ℂ):
    Matrix.trace (actualWardColorConj432 g A*actualWardColorConj432 g B*
      actualWardColorConj432 g C)=Matrix.trace (A*B*C):=by
  rw [actualWardColorConjMul432,actualWardColorConjMul432,actualWardColorConjTrace432]

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualWardIPauliTraceTwo432
#print axioms Step17Source.Occupied.Marked.actualWardIPauliTraceThree432
#print axioms Step17Source.Occupied.Marked.actualWardColorConjTraceTwo432
#print axioms Step17Source.Occupied.Marked.actualWardColorConjTraceThree432
