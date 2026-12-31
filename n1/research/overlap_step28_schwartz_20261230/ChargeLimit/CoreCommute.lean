import ChargeLimit.CoreGraph

/-! Differentiate the positive-time adjoint identity. It
implies commutation with the time insertion modulo the Gram
radical, including for noncommutative polynomials. -/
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
namespace Gaps.Calculus
variable (b : Calculus G S q χ) (p : MatesOn G S q ⊤)
include b p

theorem commute_entry (a : Expression q A B) (ht : 0 < t) (x y : D) :
    G y (S t 0 (A (q.lower 3 x))) = G y (S t 0 (q.lower 3 (A x))) := by
  have h := a.paired b p
  have he := (b.time t ht y (A x)).unique ((b.time t ht (B y) x).congr_of_eventuallyEq
    (by
      filter_upwards [lt_mem_nhds ht] with r hr
      exact h r hr y x))
  rw [h t ht]
  exact (neg_injective he).symm

theorem commute_eval (a : Expression q A B) (C : Carrier G) (x : D) :
    C.eval (A (q.lower 3 x)) = C.eval (q.lower 3 (A x)) := by
  apply C.words.total.eq_of_inner_right ℂ
  intro y
  rw [C.form,C.form]
  refine tendsto_nhds_unique_of_eventuallyEq (b.shifts.at_zero C _ _)
    (b.shifts.at_zero C _ _) ?_
  filter_upwards [eventually_mem_nhdsWithin] with t ht
  exact b.commute_entry p a ht x y

theorem commute_linked (a : Expression q A B) (ht : Linked C (q.lower 3) u v)
    (ha : Linked C A u w) (hv : Linked C A v z) : Linked C (q.lower 3) w z := by
  have e := Expression.lower b.built 3
  rw [e.linked_iff b p]
  intro x
  rw [← (a.linked_iff b p).mp ha,b.commute_eval p a.swap C,
    (e.linked_iff b p).mp ht,(a.linked_iff b p).mp hv]

end Gaps.Calculus
end ChargeLimit.Heat
