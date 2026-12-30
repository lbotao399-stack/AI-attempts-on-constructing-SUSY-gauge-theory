import OrderedMass.Classes

/-! From the period box to the precise increasing-period quantifiers in the B7 proposition. -/
noncomputable section
namespace OrderedMass
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology GoT LatticeGap MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01
open LatticeDag LatticeDag.BoundsSplit LatticeDag.Compact
variable {tr : Trajectory} {R : Renormalization tr} {D : Notes tr} {i N : ℕ}
variable {z y : ℕ → ℕ → Label → Test → ℂ} {w : Word} {d K : ℝ}
open LatticeDag.Ordered
variable {R' : Renormalization tr} {z' : Subtraction} {𝓥 : Finset Label}
variable {k r r' : ℕ} {δ M η : ℝ}

theorem box_fits {ρ : ℝ} (hi : 2 * (ρ + δ) ≤ tr.side i)
    (h : UnitWord 𝓥 k r δ (Metric.closedBall 0 ρ) w) : Plain tr i 𝓥 k r δ 1 w := by
  refine ⟨h.len,h.label,?_,h.norm,h.sep⟩
  intro p hp x hx μ
  have hx' := h.supp p hp hx
  rw [mem_closedBall_zero_iff] at hx'
  have hμ := PiLp.norm_apply_le x μ
  rw [Real.norm_eq_abs] at hμ
  linarith

theorem mass_of_boxes (h : InsideComparison R z D) : MassComparisonO R z D := by
  obtain ⟨r,h⟩ := h
  intro V k ρ ε hV hε
  refine ⟨r V k, ?_⟩
  filter_upwards [h,tr.side_lim.eventually_ge_atTop (2*(ρ+ε))] with i h hi
  intro η hη
  filter_upwards [h V k ε 1 η hV hε hη] with N h
  intro w hw
  exact h w (box_fits hi hw)

#print axioms OrderedMass.box_fits
#print axioms OrderedMass.mass_of_boxes

end OrderedMass
end
