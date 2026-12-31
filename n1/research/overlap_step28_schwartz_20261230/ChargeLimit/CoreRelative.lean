import ChargeLimit.CoreApproximation
import ChargeLimit.CoreCommute

/-! Each individual variation is bounded relative to the
time generator. This bound passes to its full graph domain. -/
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

theorem charge_estimate (o : Bool) (i : Fin 2) (C : Carrier G) (x : D) :
    ‖C.eval (variation q o i x)‖^2 ≤ 4 * ‖C.eval x‖ * ‖C.eval (q.lower 3 x)‖ := by
  let y := variation q o i x
  have hy := (continuous_re.tendsto _).comp (b.shifts.at_zero C y y)
  have hx := ((continuous_re.tendsto _).comp
    (b.shifts.at_zero C x (q.lower 3 x))).const_mul 4
  have h : (G y y).re ≤ 4 * (G x (q.lower 3 x)).re :=
    le_of_tendsto_of_tendsto hy hx (eventually_mem_nhdsWithin.mono
      (fun _ ht => b.component p ht o i x))
  rw [C.square,← C.form] at h
  rw [mul_assoc]
  exact h.trans (mul_le_mul_of_nonneg_left
    ((re_le_norm _).trans (norm_inner_le_norm _ _)) (by norm_num))

lemma relative (o : Bool) (i : Fin 2) (C : Carrier G) (x : D) :
    ‖C.eval (variation q o i x)‖ ≤ ‖C.eval x‖ + ‖C.eval (q.lower 3 x)‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  linarith only [b.charge_estimate p o i C x,
    sq_nonneg (‖C.eval x‖ - ‖C.eval (q.lower 3 x)‖)]

theorem on_time (o : Bool) (i : Fin 2) (ht : Linked C (q.lower 3) u v) :
    ∃ w, Linked C (variation q o i) u w ∧ ‖w‖ ≤ ‖u‖ + ‖v‖ :=
  ht.extend (b.pair p o i) b.shifts (b.relative p o i C)

theorem on_time_bound (o : Bool) (i : Fin 2) (ht : Linked C (q.lower 3) u v)
    (hw : Linked C (variation q o i) u w) : ‖w‖ ≤ ‖u‖ + ‖v‖ := by
  obtain ⟨z,hz,he⟩ := b.on_time p o i ht
  rwa [(Expression.charge o i).linked_unique b p hw hz]

end Gaps.Calculus
end ChargeLimit.Heat
