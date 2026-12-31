import ChargeLimit.FreeGramBump

/-! One common support suffices for all 576 entries at every prescribed tolerance. -/
noncomputable section
open Paper Matrix MeasureTheory Filter
open scoped Matrix.Norms.L2Operator Topology SchwartzMap InnerProductSpace
namespace ChargeLimit.FreeGram
open Cube Tubes
variable {x : Space} {d e : Cube.Pair} {i j k l α β : Fin 4} {a b : Cube.Input}
variable {g : Test} {p : Space × Space}

open Metric

structure Near (g : Test) (ε : ℝ) : Prop extends Free.Probe g where
  mass : (∫ y, g y) = 1
  estimate : ∀ p ∈ Free.region g, ∀ a b, ‖gram (Born.sep p) a b - diag a b‖ ≤ ε

theorem near {ε : ℝ} (he : 0 < ε) : ∃ g, Near g ε := by
  have h : ∀ᶠ p in 𝓝 (theta center,center), ∀ a b,
      ‖gram (Born.sep p) a b - diag a b‖ < ε := by
    refine eventually_all.mpr fun a => eventually_all.mpr fun b => ?_
    have hc : ContinuousAt (fun p => gram (Born.sep p) a b) (theta center,center) :=
      (cont (separation.symm ▸ pole_ne : Born.sep (theta center,center) ≠ 0) a b).comp
        Born.sep.continuous.continuousAt
    have ht : ∀ᶠ p in 𝓝 (theta center,center),
        gram (Born.sep p) a b ∈ ball (gram (Born.sep (theta center,center)) a b) ε :=
      hc.tendsto (ball_mem_nhds _ he)
    simpa only [mem_ball,dist_eq_norm,separation,axis] using ht
  obtain ⟨δ,hδ,hd⟩ := Metric.mem_nhds_iff.mp h
  obtain ⟨g,hg,hm,hs⟩ := small (min (δ/2) (1/4)) (by positivity) (min_le_right _ _)
  refine ⟨g,hg,hm,fun p hp a b => le_of_lt (hd ?_ a b)⟩
  have h₁ := mem_closedBall.mp (hs (reflect_support hp.1))
  have h₂ := mem_closedBall.mp (hs hp.2)
  have hlt := (min_le_left (δ/2) (1/4:ℝ)).trans_lt (half_lt_self hδ)
  rw [mem_ball,Prod.dist_eq,max_lt_iff]
  change dist p.1 (theta center) < δ ∧ dist p.2 center < δ
  rw [← theta.isometry.dist_eq p.1,theta_twice]
  exact ⟨h₁.trans_lt hlt,h₂.trans_lt hlt⟩

end ChargeLimit.FreeGram
