import ChargeLimit.CoreAlgebra

/-! Equality modulo null vectors on the generating words
implies equality on the entire smooth space. The reflected
partner then vanishes there as well. -/
noncomputable section
open Paper Filter MeasureTheory Set
open scoped Topology InnerProductSpace SchwartzMap
namespace ChargeLimit.Heat
variable {D : Type} [AddCommGroup D] [Module ℂ D]
variable {G : Entries D} {S : ℝ → Three → D → D} {s t r : ℝ}
variable {A B T U : D →ₗ[ℂ] D} {x y : D}
open Complex Physical Flux
variable {q : Action D} {χ : Fin 3} {i : Fin 2}

variable {C : Carrier G} {u v w z : C.H}
namespace Gaps.Expression
variable (b : Calculus G S q χ) (p : MatesOn G S q ⊤)
variable (a : Expression q A B) (c : Expression q T U)

include b p a

lemma dual_null (h : ∀ x, C.eval (A x) = 0) (y : D) : C.eval (B y) = 0 := by
  apply C.words.total.eq_of_inner_right ℂ
  intro x
  rw [C.form,(a.swap.paired b p).zero b.shifts C,← C.form,h,inner_zero_left,inner_zero_right]

theorem act_null (h : ∀ x, C.eval (A x) = 0) : a.act b p C = 0 := by
  ext1 x
  apply Subtype.ext
  refine a.linked_unique b p (a.value b p x) ((a.linked_iff b p).mpr fun y => ?_)
  rw [a.dual_null b p h]
  simp

theorem act_of_gram (h : ∀ x, G (A x) (A x) = 0) (C : Carrier G) : a.act b p C = 0 := by
  apply a.act_null b p
  intro x
  apply norm_eq_zero.mp
  apply sq_eq_zero_iff.mp
  rw [← C.square,h,zero_re]

end Gaps.Expression

namespace Gaps

def NoChiralFlux (G : Entries D) (q : Action D) : Prop :=
  ∀ i j x, let y := (q.left i * q.left j + q.left j * q.left i) x
           G y y = 0

lemma Expression.same_side (o : Bool) (i j : Fin 2) :
    Expression q (variation q o i * variation q o j + variation q o j * variation q o i)
      (variation q (!o) j * variation q (!o) i + variation q (!o) i * variation q (!o) j) :=
  ((charge o i).mul (charge o j)).add ((charge o j).mul (charge o i))

namespace Calculus
variable (b : Calculus G S q χ) (p : MatesOn G S q ⊤) (C : Carrier G)
variable (h : NoChiralFlux G q)
include h

theorem pure (o : Bool) (i j : Fin 2) :
    b.Q p C o i * b.Q p C o j + b.Q p C o j * b.Q p C o i = 0 := by
  let a := Expression.charge (q := q) o i
  let c := Expression.charge (q := q) o j
  have he : ((a.mul c).add (c.mul a)).act b p C = 0 := by
    cases o with
    | true => exact (Expression.same_side true i j).act_of_gram b p (h i j) C
    | false =>
      have h0 (x : D) : C.eval ((q.left j * q.left i + q.left i * q.left j) x) = 0 := by
        apply norm_eq_zero.mp
        apply sq_eq_zero_iff.mp
        rw [← C.square,h j i x,zero_re]
      exact (Expression.same_side false i j).act_null b p
        ((Expression.same_side true j i).dual_null b p h0)
  rw [(a.mul c).act_add b p (c.mul a),a.act_mul b p c,c.act_mul b p a] at he
  exact he

end Calculus
end Gaps
end ChargeLimit.Heat
