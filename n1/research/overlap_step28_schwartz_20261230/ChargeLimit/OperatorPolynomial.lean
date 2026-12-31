import ChargeLimit.OperatorBound
import ChargeLimit.OperatorProducts

/-! Formal noncommutative polynomials and their reflected
partners on the common word domain. Graph closure takes place
only after the polynomial is evaluated on that domain. -/
noncomputable section
open Paper Filter MeasureTheory Set
open scoped Topology InnerProductSpace SchwartzMap
namespace ChargeLimit.Heat
variable {D : Type} [AddCommGroup D] [Module ℂ D]
variable {G : Entries D} {S : ℝ → Three → D → D} {s t r : ℝ}
variable {A B T U : D →ₗ[ℂ] D} {x y : D}
open Complex Physical Flux
variable {q : Action D} {χ : Fin 3} {i : Fin 2}

namespace Gaps

inductive Expression (q : Action D) : Module.End ℂ D → Module.End ℂ D → Prop where
  | one : Expression q 1 1
  | charge (o : Bool) (i : Fin 2) : Expression q (variation q o i) (variation q (!o) i)
  | add {A B T U : Module.End ℂ D} (a : Expression q A B) (b : Expression q T U) : Expression q (A+T) (B+U)
  | smul (z : ℂ) {A B : Module.End ℂ D} (a : Expression q A B) : Expression q (z • A) (star z • B)
  | mul {A B T U : Module.End ℂ D} (a : Expression q A B) (b : Expression q T U) : Expression q (A*T) (U*B)

namespace Expression

lemma zero : Expression q 0 0 := by simpa using smul (0:ℂ) (one (q := q))

lemma sum {ι : Type} (s : Finset ι) (a b : ι → Module.End ℂ D)
    (h : ∀ j, Expression q (a j) (b j)) : Expression q (∑ j ∈ s, a j) (∑ j ∈ s, b j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (zero (q := q))
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact add (h i) ih

lemma swap (e : Expression q A B) : Expression q B A := by
  induction e with
  | one => exact one
  | charge o i => simpa using charge (q := q) (!o) i
  | add _ _ ia ib => exact add ia ib
  | smul z _ ia => simpa using smul (star z) ia
  | mul _ _ ia ib => exact mul ib ia

variable (b : Calculus G S q χ) (h : MatesOn G S q ⊤)
include b h

theorem paired (e : Expression q A B) : Paired G S A B := by
  induction e with
  | one => exact fun _ _ _ _ => rfl
  | charge o i => exact b.pair h o i
  | add _ _ ia ib => exact ia.add b.shifts ib
  | smul z _ ia => exact ia.smul b.shifts z
  | mul _ _ ia ib => exact ia.mul ib

theorem regular (e : Expression q A B) : Regularized G S A := by
  induction e with
  | one => exact .one b.shifts b.gram.carrier
  | charge o i => exact b.regular h o i
  | add _ _ ia ib => exact ia.add b.shifts b.gram.carrier ib
  | smul z _ ia => exact ia.smul b.shifts b.gram.carrier z
  | mul a _ ia ib => exact ia.mul b.shifts b.gram.carrier (a.paired b h) ib

theorem maximal (e : Expression q A B) (C : Carrier G) :
    (C.op A).closure = (C.op B).adjoint :=
  (e.paired b h).maximal b.shifts C (e.regular b h)

theorem closed_adjoint (e : Expression q A B) (C : Carrier G) :
    (C.op B).closure.adjoint = (C.op A).closure :=
  (e.paired b h).closed_adjoint b.shifts C (e.regular b h)

theorem selfadjoint (e : Expression q A A) (C : Carrier G) :
    IsSelfAdjoint (C.op A).closure := e.closed_adjoint b h C

end Expression
end Gaps
end ChargeLimit.Heat
