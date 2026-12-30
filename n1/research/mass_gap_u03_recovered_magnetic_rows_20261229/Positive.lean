import Recovered.Tilt

/-! A lower bound on the last transition using only the cost of reaching the flat patch. -/
noncomputable section
namespace XuGap.MagneticGrid.Recovered
open scoped BigOperators Matrix
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open MeasureTheory Filter Topology
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Config Op SU2 Link fundamental linkMeasure)
variable {n m : ℕ} {A V : Config n}
local instance (n : ℕ) : IsProbabilityMeasure (linkMeasure n) := by unfold linkMeasure; infer_instance
variable (t : Tilt m n)
def Tilt.bond : Bond m n where
  read U V := Real.exp (-t.cost U V) / t.z U
  meas := t.borel.neg.exp.div (t.z_meas.comp measurable_fst)
  pos U _ := div_nonneg (Real.exp_pos _).le (t.z_bounds U).1.le
  unit U := by
    rw [integral_div]
    exact div_self (t.z_bounds U).1.ne'

theorem Tilt.local_price {G : Set (Config n)} {C : ℝ}
    (h : ∀ U, ∀ V ∈ G, t.cost U V ≤ C) : lowerOn t.bond G (Real.exp (-C)) := by
  intro U V v
  exact (Real.exp_le_exp.mpr (neg_le_neg (h U V v))).trans
    (le_div_self (Real.exp_pos _).le (t.z_bounds U).1 (t.z_bounds U).2)

#print axioms XuGap.MagneticGrid.Recovered.Tilt.bond
#print axioms XuGap.MagneticGrid.Recovered.Tilt.local_price

end XuGap.MagneticGrid.Recovered
end
