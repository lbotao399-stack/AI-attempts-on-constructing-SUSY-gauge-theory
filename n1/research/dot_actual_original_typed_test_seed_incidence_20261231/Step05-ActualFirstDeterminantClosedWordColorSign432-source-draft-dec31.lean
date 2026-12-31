import Step05ActualFirstWindowLocalPairColorSign432
import Step05ActualFirstWindowResolventWordAbsPrice432

/-! Exact sign telescoping on original ordered first determinant
tail words, with repeated intermediate scalar coordinates and the
same root. No trace cycling, no deleting any physical read. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Matrix XuGap.ActualPhysicalWindowResidual851
open scoped BigOperators Matrix
variable {G:Type}[Fintype G][DecidableEq G]

theorem actualWindowOrderedWord_sign432 (s:G→ℝ)(hs:∀i,s i*s i=1)
    (T:Matrix G G ℝ)(i j:G)(n:ℕ)(w:Fin n→G):
    actualWindowOrderedWord432 (actualFirstSignConj432 s T) i j n w=
      s i*actualWindowOrderedWord432 T i j n w*s j:=by
  induction n generalizing i j with
  | zero=>rfl
  | succ n ih=>
    simp only [actualWindowOrderedWord432,actualFirstSignConj432,ih]
    calc
      _=(s (w 0)*s (w 0))*(s i*(T i (w 0)*
         actualWindowOrderedWord432 T (w 0) j n (fun a=>w a.succ))*s j):=by ring
      _=_:=by rw [hs,one_mul]

theorem actualWindowOrderedClosedWord_sign432 (s:G→ℝ)(hs:∀i,s i*s i=1)
    (T:Matrix G G ℝ)(i:G)(n:ℕ)(w:Fin n→G):
    actualWindowOrderedWord432 (actualFirstSignConj432 s T) i i n w=
      actualWindowOrderedWord432 T i i n w:=by
  rw [actualWindowOrderedWord_sign432 s hs]
  calc
    _=(s i*s i)*actualWindowOrderedWord432 T i i n w:=by ring
    _=_:=by rw [hs,one_mul]

/-- Same physical actual window covariance and defect at fixed u.
No assumption on a new window roster or independent matrix. -/
theorem actualFirstWindowResolventWord_sign432
    (s:G→ℝ)(hs:∀i,s i*s i=1)
    (A:Matrix G G ℝ)(O:NativeWindowRoster G)(u:ℝ)(i x:G)
    (k:ℕ)(w:Fin k→G)
    (hR:actualRtilde (actualFirstSignConj432 s A) O u=
      actualFirstSignConj432 s (actualRtilde A O u))
    (hE:actualDefect (actualFirstSignConj432 s A) O u=
      actualFirstSignConj432 s (actualDefect A O u)):
    actualFirstWindowResolventWord432 (actualFirstSignConj432 s A) O u i x k w=
      actualFirstWindowResolventWord432 A O u i x k w:=by
  unfold actualFirstWindowResolventWord432
  rw [hR,hE,actualWindowOrderedWord_sign432 s hs]
  unfold actualFirstSignConj432
  calc
    _=(s i*s i)*(s x*s x)*
      (actualRtilde A O u i x*actualWindowOrderedWord432 (actualDefect A O u) x i k w):=by ring
    _=_:=by rw [hs,hs,one_mul,one_mul]

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualFirstWindowResolventWord_sign432
