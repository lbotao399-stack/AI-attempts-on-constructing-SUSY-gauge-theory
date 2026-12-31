import ChargeLimit.CoreHeat
import ChargeLimit.FormSlope

/-! Two-sided estimates in the completion. The lower
estimate needs no domain hypothesis on the vector. -/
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

def heatCost (w : ShiftLaw G S) (C : Carrier G) (u : C.H) (t : ℝ) :=
  2 * (‖u‖ ^ 2 - ‖w.step C t 0 u‖ ^ 2)

namespace Gaps.Calculus
variable (b : Calculus G S q χ) (p : MatesOn G S q ⊤)

def damp (C : Carrier G) (ht : 0 < t) (o : Bool) (i : Fin 2) : C.H →L[ℂ] C.H :=
  ((Expression.charge o i).heated b p C ht).choose

lemma damp_word (C : Carrier G) (ht : 0 < t) (o : Bool) (i : Fin 2) (x : D) :
    b.damp p C ht o i (C.eval x) = b.shifts.step C t 0 (C.eval (variation q o i x)) :=
  ((Expression.charge o i).heated b p C ht).choose_spec.1 x

lemma damp_graph (ht : 0 < t) (o : Bool) (i : Fin 2) (u : C.H) :
    Linked C (variation q o i) (b.shifts.step C t 0 u) (b.damp p C ht o i u) :=
  ((Expression.charge o i).heated b p C ht).choose_spec.2 u

lemma damp_value (ht : 0 < t) (o : Bool) (i : Fin 2)
    (h : Linked C (variation q o i) u v) :
    b.damp p C ht o i u = b.shifts.step C t 0 v :=
  Expression.heat_value b (b.damp_word p C ht o i) h

theorem lower (ht : 0 < t) (u : C.H) :
    t * quadratic (fun o i => b.damp p C ht o i u) ≤ heatCost b.shifts C u t := by
  refine C.words.total.induction_on (p := fun v =>
    t * quadratic (fun o i => b.damp p C ht o i v) ≤ heatCost b.shifts C v t)
    u (isClosed_le (by unfold quadratic; fun_prop) (by unfold heatCost; fun_prop)) ?_
  intro x
  simp only [heatCost,b.damp_word,b.shifts.action C ht]
  exact b.lower_word p ht C x

theorem upper (hs : 0 < s) (ht : 0 < t) (u : C.H) :
    heatCost b.shifts C (b.shifts.step C s 0 u) t ≤ t * quadratic (fun o i => b.damp p C hs o i u) := by
  refine C.words.total.induction_on (p := fun v => heatCost b.shifts C (b.shifts.step C s 0 v) t ≤
    t * quadratic (fun o i => b.damp p C hs o i v)) u
    (isClosed_le (by unfold heatCost; fun_prop) (by unfold quadratic; fun_prop)) ?_
  intro x
  rw [heatCost,← mul_apply_eq_comp,← b.shifts.compose C ht hs,zero_add,add_comm t s]
  simp only [b.damp_word,b.shifts.action C hs,b.shifts.action C (add_pos hs ht)]
  exact b.upper_word p hs ht C x

end Gaps.Calculus
end ChargeLimit.Heat
