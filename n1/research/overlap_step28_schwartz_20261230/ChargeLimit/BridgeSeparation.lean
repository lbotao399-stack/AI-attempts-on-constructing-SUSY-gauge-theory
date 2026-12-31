import ChargeLimit.CoreHeat
import ChargeLimit.CoreFaithful

/-! Membership in a closed polynomial graph can be tested
after any one strictly positive heat. Neither test vector
needs prior regularity. -/
noncomputable section
open Paper Filter MeasureTheory Set
open scoped Topology InnerProductSpace SchwartzMap
namespace ChargeLimit.Heat
variable {D : Type} [AddCommGroup D] [Module ℂ D]
variable {G : Entries D} {S : ℝ → Three → D → D} {s t r : ℝ}
variable {A B T U : D →ₗ[ℂ] D} {x y : D}
open Complex Physical Flux
variable {q : Action D} {χ : Fin 3} {i : Fin 2}

variable {C : Carrier G} {u v : C.H}
namespace Gaps.Expression
variable (b : Calculus G S q χ) (p : MatesOn G S q ⊤)
variable (a : Expression q A B)
include b p a

theorem both (ht : 0 < t) (h : Linked C A u v) :
    Linked C A (b.shifts.step C t 0 u) (b.shifts.step C t 0 v) :=
  h.maps _ _ (fun x =>
    (C.op A).graph.le_topologicalClosure ((a.paired b p).on_graph b.shifts C ht x))

theorem at_heat (ht : 0 < t) :
    Linked C A (b.shifts.step C t 0 u) (b.shifts.step C t 0 v) ↔ Linked C A u v := by
  refine ⟨fun h => ?_,a.both b p ht⟩
  apply (C.op A).graph.isClosed_topologicalClosure.mem_of_tendsto
    ((b.shifts.recovery C u).prodMk_nhds (b.shifts.recovery C v))
  filter_upwards [eventually_mem_nhdsWithin] with s hs
  obtain ⟨L,_,hL⟩ := a.heated b p C hs
  have he (z : C.H) : b.shifts.step C s 0 (b.shifts.step C t 0 z) =
      b.shifts.step C t 0 (b.shifts.step C s 0 z) := by
    rw [← mul_apply_eq_comp,← mul_apply_eq_comp,← b.shifts.compose C hs ht,
      ← b.shifts.compose C ht hs,add_comm s t]
  have hg := a.both b p hs h
  rw [he,he] at hg
  have eq := b.shifts.faithful C ht 0 (a.linked_unique b p hg (a.both b p ht (hL u)))
  change Linked C A (b.shifts.step C s 0 u) (b.shifts.step C s 0 v)
  rw [eq]
  exact hL u

theorem separated (ht : 0 < t) :
    Linked C A u v ↔ ∀ x,
      ⟪C.eval (S t 0 (B x)),u⟫_ℂ = ⟪C.eval (S t 0 x),v⟫_ℂ := by
  rw [← a.at_heat b p ht,a.linked_iff b p]
  simp only [Paired.reflected b.shifts C ht]

end Gaps.Expression
end ChargeLimit.Heat
