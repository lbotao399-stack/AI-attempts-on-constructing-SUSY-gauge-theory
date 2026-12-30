import LoGermClaim

/-!
# Continuity follows from the real restrictions of the projected discs
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
namespace LorentzGerm
variable {T : Theory} {c : ℝ → T.H}

theorem continuous_disc (h : Disc T c) : Continuous c := by
  refine continuous_iff_continuousAt.mpr fun a => ?_
  obtain ⟨δ,p,W,d,r⟩ := h.2 a
  have e : ContinuousAt W 0 :=
    (d.continuousOn.continuousAt (Metric.ball_mem_nhds _ p))
  have t : ContinuousAt (fun x : ℝ => W ((x-a:ℝ):ℂ)) a := by
    have k : ContinuousAt W ((a-a:ℝ):ℂ) := by simpa using e
    exact ContinuousAt.comp (f := fun x : ℝ => ((x-a:ℝ):ℂ)) k (by fun_prop)
  apply t.congr
  filter_upwards [Metric.ball_mem_nhds a p] with x hx
  have k := (r (x-a) (by simpa only [Metric.mem_ball,Real.dist_eq] using hx)).1
  rwa [add_sub_cancel] at k

#print axioms LorentzGerm.continuous_disc
end LorentzGerm
