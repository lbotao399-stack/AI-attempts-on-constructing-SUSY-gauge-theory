import ChargeLimit.HeatMoveWord
import ChargeLimit.SmoothGraph

/-! Right continuity of the positive heat semigroup is needed only on
the generated space. It follows there even for a degenerate flow. -/
noncomputable section
open Paper MeasureTheory Filter Set
open scoped Topology SchwartzMap
namespace ChargeLimit.Heat
open Ordered Tubes
open scoped InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

open Physical GNS
variable {K : Flow E} {A : Rows K} {r : ℝ}

lemma tick_continuous : Continuous tick := by unfold tick atTime; fun_prop

namespace Flow

def recovered (K : Flow E) : Submodule ℂ E where
  carrier := {x | Tendsto (fun s => K.act (tick s) x) (𝓝[>] 0) (𝓝 x)}
  zero_mem' := by simp only [mem_setOf_eq,map_zero]; exact tendsto_const_nhds
  add_mem' := by
    rintro x y hx hy
    simp only [mem_setOf_eq,map_add] at *
    exact hx.add hy
  smul_mem' := by
    rintro c x hx
    simp only [mem_setOf_eq,map_smul] at *
    exact hx.const_smul c

omit [CompleteSpace E] in
lemma recover {x : E} (hx : x ∈ K.recovered) :
    Tendsto (fun s => K.act (tick s) x) (𝓝[>] 0) (𝓝 x) := hx

omit [CompleteSpace E] in
lemma closed_recovered (K : Flow E) : IsClosed (K.recovered : Set E) := by
  refine isClosed_of_closure_subset fun x hx => ?_
  change Tendsto _ _ _
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨y,hy,hxy⟩ := Metric.mem_closure_iff.mp hx (ε/3) (by positivity)
  filter_upwards [(self_mem_nhdsWithin : Ioi (0:ℝ) ∈ 𝓝[>] 0),
    Metric.tendsto_nhds.mp (K.recover hy) (ε/3) (by positivity)] with s hs ht
  have hd : dist (K.act (tick s) x) (K.act (tick s) y) ≤ dist x y := by
    rw [dist_eq_norm,dist_eq_norm,← map_sub]
    exact contract_vec (K.contract _ (tick_future hs)) _
  have hu := dist_triangle (K.act (tick s) x) (K.act (tick s) y) x
  have hv := dist_triangle (K.act (tick s) y) y x
  rw [dist_comm y x] at hv
  linarith

omit [CompleteSpace E] in
lemma recover_range {z : Four} (hz : z ∈ future) (x : E) : K.act z x ∈ K.recovered := by
  have ht : Tendsto (fun t => tick t + z) (𝓝[>] 0) (𝓝 z) := by
    simpa using ((tick_continuous.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s:=Ioi 0))).add_const z
  have hm := (K.holomorphic.continuousOn.continuousAt (future_open.mem_nhds hz)).tendsto.comp ht
  refine (((ContinuousLinearMap.apply ℂ E x).continuous.tendsto _).comp hm).congr' ?_
  filter_upwards [(self_mem_nhdsWithin : Ioi (0:ℝ) ∈ 𝓝[>] 0)] with t ht'
  change K.act (tick t + z) x = _
  rw [K.join _ (tick_future ht') _ hz]
  rfl

end Flow

lemma Smeared.recover (B : Smeared K) (hr : 0 < r) (f : Test) (v : E) :
    B.regular r f v ∈ K.recovered := by
  let L : EndOp E →L[ℂ] E := ContinuousLinearMap.apply ℂ E v
  have hi := B.regular_integrable hr f
  change L (∫ x, f x • B.lifted r x) ∈ _
  rw [← L.integral_comp_comm hi]
  have hu : (∫ x, L (f x • B.lifted r x)) ∈ K.recovered.topologicalClosure := by
    refine Spectral.integral_closure _ _
      (L.continuous.comp (f.continuous.smul (B.lifted_cont hr))) (L.integrable_comp hi) ?_
    intro x
    rw [map_smul]
    exact K.recovered.smul_mem _ (K.recover_range (front_mem (half_pos hr) x)
      (B.point (r/2) (K.move (r/2) (-x) v)))
  exact (closure_minimal (Subset.refl _) K.closed_recovered) hu

lemma Rows.recover_run (A : Rows K) (V : UnitEnd K) (n : ℕ) (w : Word) :
    A.run (uniform n) w V.vec ∈ K.recovered := by
  cases w with
  | nil => exact K.fixed_iff.mp V.fixed ▸ K.recover_range (tick_future one_pos) V.vec
  | cons e w =>
    rcases e with ⟨l,f⟩
    exact (A l).recover (node_pos n) f (A.run (uniform n) w V.vec)

namespace Reflected
variable (ha : Reflected A) (V : UnitEnd K)
include ha

theorem recovered (w : Word) : A.vector V w ∈ K.recovered :=
  K.closed_recovered.mem_of_tendsto (ha.vector_limit V shrinks_uniform w)
    (Eventually.of_forall fun n => A.recover_run V n w)

theorem shift_estimate (w : Word) (a : X) : ‖A.vector V (shiftWord a w)‖ ≤ ‖A.vector V w‖ := by
  refine le_of_tendsto (K.recover (ha.recovered V (shiftWord a w))).norm ?_
  filter_upwards [(self_mem_nhdsWithin : Ioi (0:ℝ) ∈ 𝓝[>] 0)] with s hs
  rw [← ha.translation V w hs]
  exact contract_vec (K.move_norm hs a) _

end Reflected
end ChargeLimit.Heat
