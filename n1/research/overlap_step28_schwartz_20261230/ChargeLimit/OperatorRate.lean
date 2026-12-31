import ChargeLimit.OperatorDirection
import ChargeLimit.OperatorTranslation

/-! The time jet is the imaginary derivative and the
spatial jets are real derivatives. Compare with the same
holomorphic rate operator at a positive height. -/
noncomputable section
open Paper Filter MeasureTheory Set
open scoped Topology InnerProductSpace SchwartzMap
namespace ChargeLimit.Heat
variable {D : Type} [AddCommGroup D] [Module ℂ D]
variable {G : Entries D} {S : ℝ → Three → D → D} {s t r : ℝ}
variable {A B T U : D →ₗ[ℂ] D} {x y : D}
open Complex Physical Flux
variable {q : Action D} {χ : Fin 3} {i : Fin 2}
variable {C : Carrier G} {μ : Fin 4}
namespace Evolution
variable (V : Evolution C S) (b : Gaps.Calculus G S q χ)

theorem tick_action (ht : 0 < t) (x : D) :
    V.flow.act (tick t) (C.eval x) = C.eval (S t 0 x) := by
  simpa only [Flow.spatial,locate_zero,add_zero] using V.action t ht 0 x

include b

lemma vertical (ht : 0 < t) (x : D) :
    I • V.flow.rate t (basis 3) (C.eval x) = -V.flow.act (tick t) (C.eval (q.lower 3 x)) := by
  apply C.words.total.eq_of_inner_right ℂ
  intro y
  have hd := ((innerSL ℂ (C.eval y)).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt _
    (V.flow.directional ht (basis 3) (C.eval x) I)
  have ha : HasDerivAt (fun r => G y (S (t+r) 0 x))
      ⟪C.eval y,I • V.flow.rate t (basis 3) (C.eval x)⟫_ℂ 0 := by
    apply hd.congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds (show -t < 0 by linarith)] with r hr
    change G y (S (t+r) 0 x) = ⟪C.eval y,V.flow.line t (basis 3) (r*I) (C.eval x)⟫_ℂ
    rw [Flow.line,imaginary_line,V.tick_action (by linarith),C.form]
  have hb : HasDerivAt (fun s => G y (S s 0 x)) (-G y (S t 0 (q.lower 3 x))) (t+0) := by
    simpa only [add_zero] using b.time t ht y x
  rw [inner_neg_right,V.tick_action ht,C.form]
  exact ha.unique (hb.comp_const_add t 0)

lemma horizontal (ht : 0 < t) (x : D) (k : Fin 3) :
    V.flow.rate t (basis k.castSucc) (C.eval x) =
      I • V.flow.act (tick t) (C.eval (q.lower k.castSucc x)) := by
  apply C.words.total.eq_of_inner_right ℂ
  intro y
  have hd := V.flow.directional ht (basis k.castSucc) (C.eval x) 1
  rw [one_smul] at hd
  have hu := ((innerSL ℂ (C.eval y)).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt _ hd
  have ha : HasDerivAt (orbitEntry G S t (spatialAxis k) y x)
      ⟪C.eval y,V.flow.rate t (basis k.castSucc) (C.eval x)⟫_ℂ 0 := by
    apply hu.congr_of_eventuallyEq
    refine Eventually.of_forall fun r => ?_
    change G y (S t (r • spatialAxis k) x) =
      ⟪C.eval y,V.flow.line t (basis k.castSucc) (r*1) (C.eval x)⟫_ℂ
    rw [mul_one,Flow.line,spatial_line,← Flow.spatial,V.action t ht,C.form]
  rw [inner_smul_right,V.tick_action ht,C.form]
  simpa only [zero_smul] using ha.unique (b.space k t ht y x 0)

theorem rate (ht : 0 < t) (x : D) (μ : Fin 4) :
    V.flow.rate t (basis μ) (C.eval x) = I • V.flow.act (tick t) (C.eval (q.lower μ x)) := by
  cases μ using Fin.lastCases with
  | last =>
    rw [show Fin.last 3 = (3:Fin 4) by rfl]
    have h := congrArg (fun v : C.H => -I • v) (V.vertical b ht x)
    simpa only [smul_smul,neg_mul,I_mul_I,neg_neg,one_smul,smul_neg,neg_smul] using h
  | cast k => exact V.horizontal b ht x k

theorem rate_closure {u v : C.H} (hp : (u,v) ∈ (C.op (q.lower μ)).graph.topologicalClosure)
    (ht : 0 < t) : V.flow.rate t (basis μ) u = I • V.flow.act (tick t) v := by
  have hc : IsClosed {p : C.H × C.H |
      V.flow.rate t (basis μ) p.1 = I • V.flow.act (tick t) p.2} :=
    isClosed_eq (by fun_prop) (by fun_prop)
  refine closure_minimal ?_ hc hp
  intro p he
  obtain ⟨z,rfl⟩ := (C.op (q.lower μ)).mem_graph_iff'.mp he
  change V.flow.rate t (basis μ) z.1 = I • V.flow.act (tick t) (C.field _ z)
  rw [C.as_field,← C.eval_back z,V.rate b ht]

end Evolution
end ChargeLimit.Heat
