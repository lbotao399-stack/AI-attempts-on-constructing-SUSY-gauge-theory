import ChargeLimit.CoreInvariant

/-! Actual linear endomorphisms of the common smooth
domain, with the same products and grading coefficients. -/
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

def output (u : C.smooth (q.lower 3)) : C.smooth (q.lower 3) :=
  ⟨(a.invariant b p u.property).choose,(a.invariant b p u.property).choose_spec.1⟩

lemma linked_output (u : C.smooth (q.lower 3)) :
    Linked C A u (a.output b p u) := (a.invariant b p u.property).choose_spec.2

def act (C : Carrier G) : Module.End ℂ (C.smooth (q.lower 3)) where
  toFun := a.output b p
  map_add' x y := Subtype.ext (a.linked_unique b p (a.linked_output b p _)
    ((a.linked_output b p x).plus (a.linked_output b p y)))
  map_smul' z x := Subtype.ext (a.linked_unique b p (a.linked_output b p _)
    ((a.linked_output b p x).scale z))

lemma value (u : C.smooth (q.lower 3)) :
    Linked C A u (a.act b p C u) := a.linked_output b p u

lemma act_eq {B' : Module.End ℂ D} (a' : Expression q A B') (C : Carrier G) :
    a.act b p C = a'.act b p C := by
  ext1 x
  exact Subtype.ext (a.linked_unique b p (a.value b p x) (a'.value b p x))

lemma act_congr (e : A = T) (C : Carrier G) : a.act b p C = c.act b p C := by
  subst T
  exact a.act_eq b p c C

lemma act_add (C : Carrier G) :
    (a.add c).act b p C = a.act b p C + c.act b p C := by
  ext1 x
  exact Subtype.ext ((a.add c).linked_unique b p ((a.add c).value b p x)
    (a.linked_add b p c (a.value b p x) (c.value b p x)))

lemma act_smul (z : ℂ) (C : Carrier G) :
    (a.smul z).act b p C = z • a.act b p C := by
  ext1 x
  exact Subtype.ext ((a.smul z).linked_unique b p ((a.smul z).value b p x)
    (a.linked_smul b p (a.value b p x) z))

lemma act_mul (C : Carrier G) :
    (a.mul c).act b p C = a.act b p C * c.act b p C := by
  ext1 x
  exact Subtype.ext ((a.mul c).linked_unique b p ((a.mul c).value b p x)
    (a.linked_mul b p c (a.value b p (c.act b p C x)) (c.value b p x)))

lemma act_zero (C : Carrier G) :
    (zero (q := q)).act b p C = 0 := by
  ext1 x
  apply Subtype.ext
  exact zero.linked_unique b p (zero.value b p x)
    ((zero.linked_iff b p).mpr fun y => by simp)

lemma act_one (C : Carrier G) :
    (one (q := q)).act b p C = 1 := by
  ext1 x
  exact Subtype.ext (one.linked_unique b p (one.value b p x)
    ((one.linked_iff b p).mpr fun _ => rfl))

end Gaps.Expression
end ChargeLimit.Heat
