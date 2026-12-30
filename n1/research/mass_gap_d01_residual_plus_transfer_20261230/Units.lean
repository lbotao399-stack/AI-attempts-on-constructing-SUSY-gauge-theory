import LatticeGap.Limit

/-! The real two-letter normalization, with harmless extension to early cutoffs. -/
noncomputable section
namespace MassLift
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology LatticeGap

theorem lattice_mass_lim (tr : Trajectory) (i : ℕ) :
    Tendsto (tr.m i) atTop (𝓝 0) := by
  have h := (tr.m_lim i 0).mul tr.a_lim
  simpa only [pow_zero, mul_one, div_mul_cancel₀ _ (tr.a_pos _).ne', zero_mul] using h

/-- The formula is needed only on the tail at each fixed period.
The extension keeps the global growth estimate valid at every regulator. -/
def twoSlots (tr : Trajectory) (i N : ℕ) : ℝ :=
  (max (1/2) (1 - tr.m i N))⁻¹

theorem twoSlots_bound (tr : Trajectory) (i N : ℕ) :
    ‖(twoSlots tr i N : ℂ)‖ ≤ 2 := by
  have h : 1 / 2 ≤ max (1 / 2 : ℝ) (1 - tr.m i N) := le_max_left _ _
  have h0 : 0 < max (1 / 2 : ℝ) (1 - tr.m i N) := lt_of_lt_of_le (by norm_num) h
  rw [Complex.norm_real, Real.norm_eq_abs, twoSlots, abs_of_pos (inv_pos.mpr h0),
      inv_le_iff_one_le_mul₀ h0]
  linarith

theorem twoSlots_eventually (tr : Trajectory) (i : ℕ) :
    ∀ᶠ N in atTop, twoSlots tr i N = (1 - tr.m i N)⁻¹ := by
  filter_upwards [(lattice_mass_lim tr i).eventually
    (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1/2))] with N h
  exact congrArg Inv.inv (max_eq_right (by linarith))

theorem twoSlots_lim (tr : Trajectory) (i : ℕ) :
    Tendsto (fun N => (twoSlots tr i N : ℂ)) atTop (𝓝 1) := by
  have e : Tendsto (fun N => 1 - tr.m i N) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (lattice_mass_lim tr i)
  have h : Tendsto (twoSlots tr i) atTop (𝓝 1) := by
    have q : Tendsto (fun N => (1 - tr.m i N)⁻¹) atTop (𝓝 1) := by
      simpa only [inv_one] using e.inv₀ one_ne_zero
    exact q.congr' ((twoSlots_eventually tr i).mono fun _ k => k.symm)
  simpa using h.ofReal

#print axioms MassLift.lattice_mass_lim
#print axioms MassLift.twoSlots
#print axioms MassLift.twoSlots_bound
#print axioms MassLift.twoSlots_eventually
#print axioms MassLift.twoSlots_lim

end MassLift
end
