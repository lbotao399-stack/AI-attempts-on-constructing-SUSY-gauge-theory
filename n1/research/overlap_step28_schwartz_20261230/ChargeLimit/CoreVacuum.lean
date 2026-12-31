import ChargeLimit.CoreCovariance

/-! Joint kernel of the four closed variations. No
uniqueness, sector selection or chiral relation is assumed. -/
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

theorem kills (h : Linked C (q.lower 3) u 0) (o : Bool) (i : Fin 2) :
    Linked C (Gaps.variation q o i) u 0 := by
  obtain ⟨f,hf,hg⟩ := h.approximate
  apply Linked.of_limit f (b.pair p o i) b.shifts hf
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have ht := ((hf.norm.const_mul 4).mul hg.norm).sqrt
  rw [norm_zero,mul_zero,Real.sqrt_zero] at ht
  exact squeeze_zero (fun n => norm_nonneg _) (fun n =>
    Real.le_sqrt_of_sq_le (b.charge_estimate p o i C (f n))) ht

theorem zero_generator (h : ∀ o i, Linked C (Gaps.variation q o i) u 0) (μ : Fin 4) :
    Linked C (q.lower μ) u 0 := by
  have ha (i j : Fin 2) : Linked C (q.anti i j) u 0 := by
    let a := Expression.charge (q := q) true i
    let c := Expression.charge (q := q) false j
    have hz := (a.mul c).linked_add b p (c.mul a)
      (a.linked_mul b p c ((C.op _).graph.topologicalClosure.zero_mem) (h false j))
      (c.linked_mul b p a ((C.op _).graph.topologicalClosure.zero_mem) (h true i))
    rw [add_zero] at hz
    exact hz
  have he (i j : Fin 2) (x : D) : ⟪C.eval (q.anti i j x),u⟫_ℂ = 0 :=
    (((Expression.anti q j i).linked_iff b p).mp (ha j i) x).trans (inner_zero_right _)
  rw [(Expression.lower b.built μ).linked_iff b p]
  intro x
  rw [← resolve_lower b.built μ]
  simp [he]

end Gaps.Calculus

namespace Evolution
variable (V : Evolution C S) (b : Gaps.Calculus G S q χ) (p : Gaps.MatesOn G S q ⊤)
include V b p

theorem ground (u : C.H) : u ∈ V.full.rep.fixedSpace ↔ Linked C (q.lower 3) u 0 := by
  constructor
  · intro hu
    rw [V.linked_generator b p,smul_zero]
    have he : V.orbit 3 u = fun _ => u := funext fun t => hu (t • basis 3)
    rw [he]
    exact hasDerivAt_const _ _
  intro h
  apply all_axes (pred := fun x => V.full.edge x u = u) (V.full.zero u)
  · intro x y hx hy
    rw [V.full.add,hy,hx]
  intro μ r
  have hv := b.zero_generator p (b.kills p h) μ
  have hd (s : ℝ) : HasDerivAt (V.orbit μ u) 0 s := by
    have he : V.orbit μ (0:C.H) s = 0 := map_zero (V.full.rep.op (s • basis μ))
    simpa only [he,smul_zero] using V.orbit_derivative b p hv s
  exact (is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
    (fun s => (hd s).deriv) r 0).trans (by simp [orbit,V.full.zero])

theorem kernel (u : C.H) :
    u ∈ V.flow.fixed ↔ ∀ o i, Linked C (Gaps.variation q o i) u 0 := by
  rw [V.full.fixed,V.ground b p]
  exact ⟨b.kills p,fun h => b.zero_generator p h 3⟩

end Evolution
end ChargeLimit.Heat
