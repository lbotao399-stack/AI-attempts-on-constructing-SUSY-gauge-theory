import WardDag.StressOrdinary

noncomputable section

open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace

open Complex Matrix Filter Topology MeasureTheory

namespace GoT

theorem WardProof.inDiamond_of_compact (h : Test) (hc : HasCompactSupport h) : ∃ ρ, InDiamond ρ h := by
  have c : Continuous fun x : E4 => |x 0| + √(spaceSq x) := by unfold spaceSq; fun_prop
  obtain ⟨M, hM⟩ := (hc.isCompact.image c).bddAbove
  exact ⟨M + 1, fun x hx => (hM ⟨x, hx, rfl⟩).trans_lt (by linarith)⟩

/-- N15, no hypothesis. -/
theorem WardProof.StressOrdinary : Ward.StressOrdinary := by
  intro T s ν V h hc
  obtain ⟨ρ, hρ⟩ := WardProof.inDiamond_of_compact h hc
  filter_upwards [eventually_gt_atTop (2 * ρ)] with r hr f hf
  exact s.stress_charge ν V h f ρ r (2 * r) hρ (by linarith) hf

end GoT
