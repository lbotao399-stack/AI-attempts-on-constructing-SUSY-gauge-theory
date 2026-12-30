import SectorFourth.Temporal
import SectorFourth.FreeLimit

/-! Vanishing of all terms connecting the two time halves or a displaced point. -/
noncomputable section
namespace SectorFourth
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology
open scoped ComplexConjugate

theorem free_decay (a b : Double Leg)
    (h : chir a ≠ chir b →
      orient (vertex a) - orient (vertex b) ≠ 0 ∨ spatial (vertex a) - spatial (vertex b) ≠ 0) :
    Tendsto (fun n => free (centre n) a b) atTop (𝓝 0) := by
  by_cases ha : (leg a).colour = (leg b).colour ∧ chir a ≠ chir b
  · simp only [free,if_pos ha,centre_diff,restrict_plane]
    exact affine_decay _ _ _ _ _ (h ha.2)
  · simp only [free,if_neg ha]; exact tendsto_const_nhds

theorem packet_limit (a b : Double Leg) :
    Tendsto (fun n => free (centre n) a b) atTop (𝓝 (separate axis a b)) := by
  cases a with
  | inl a =>
    cases b with
    | inr b => exact free_decay _ _ (fun _ => Or.inl (across a b))
    | inl b =>
      by_cases h : a.moved || b.moved
      · simp only [separate,axis,if_pos h,map_zero]
        apply free_decay
        intro hn
        apply Or.inr
        exact drift (fun e => hn (congrArg (fun i => !plus i) e)) h
      · simp only [left_active _ _ _ h,separate]
        exact tendsto_const_nhds
  | inr a =>
    cases b with
    | inl b => exact free_decay _ _ (fun _ => Or.inl (back a b))
    | inr b =>
      by_cases h : a.moved || b.moved
      · simp only [separate,axis,if_pos h]
        apply free_decay
        intro hn
        apply Or.inr
        exact drift (fun e => hn (congrArg plus e)) h
      · simp only [right_active _ _ _ h,separate]
        exact tendsto_const_nhds

#print axioms SectorFourth.free_decay
#print axioms SectorFourth.packet_limit

end SectorFourth
end
