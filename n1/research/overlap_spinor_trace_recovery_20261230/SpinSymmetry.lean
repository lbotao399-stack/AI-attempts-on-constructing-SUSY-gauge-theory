import StripRows
import StripColumns
import UnpackSpin

/-!
# Detection of stress symmetry by the two alternating spin matrices
-/
noncomputable section
open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex
open GoT GoT.Theory
namespace TraceBalance
variable {T : Theory}

theorem seen_of_eps (T : Theory) (W : Fin 4 → Fin 4 → T.L)
    (x : Fin 2 → Fin 2 → Fin 4 → Fin 4 → ℂ) (y : T.L)
    (h : ∀ a b, test T (x a b) W = eps a b • y) : Seen T W x := by
  unfold Seen
  rw [h, h, h, h, show eps 0 0 = 0 from rfl, show eps 1 1 = 0 from rfl,
    show eps 0 1 = 1 from rfl, show eps 1 0 = -1 from rfl]
  simp

theorem symmetric (T : Theory) (y z : T.L)
    (h : ∀ a b, test T (row a b) (up T) = eps a b • y)
    (k : ∀ a b, test T (col a b) (down T) = eps a b • z) :
    ∀ μ ν, T.Θ μ ν = T.Θ ν μ := by
  have p : Seen T T.Θ row := by
    have e := seen_of_eps T _ _ y h
    unfold Seen at e
    rw [strip_row00, strip_row11, strip_rowsum] at e
    exact e
  have q : Seen T T.Θ col := by
    have e := seen_of_eps T _ _ z k
    unfold Seen at e
    rw [strip_col00, strip_col11, strip_colsum] at e
    exact e
  have e := recover_skew T T.Θ p q
  simp only [skew, sub_eq_zero] at e
  obtain ⟨a,b,c,d,f,g⟩ := e
  intro μ ν
  fin_cases μ <;> fin_cases ν
  · exact rfl
  · exact a
  · exact b
  · exact c
  · exact a.symm
  · exact rfl
  · exact d
  · exact f
  · exact b.symm
  · exact d.symm
  · exact rfl
  · exact g
  · exact c.symm
  · exact f.symm
  · exact g.symm
  · exact rfl

#print axioms TraceBalance.seen_of_eps
#print axioms TraceBalance.symmetric
end TraceBalance
