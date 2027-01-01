import SignedPressure.Padding

/-! The lower comparison holds outside sets of arbitrarily small measure. The cutoff limit is taken at each sufficiently late period. -/

noncomputable section

open Filter Topology Set Function
open scoped ENNReal
open MeasureTheory VacuumShare
namespace SignedPressure

open LatticeGap LatticeDag LatticeDag.Energy SlopeSelection RealSlopes FirstPeriod TrialShift PressureRatio
variable {X : Model} {u : ℕ → ℝ}

theorem lower_panel (g : Input X u) :
    SmallOn (coreWindow X) (fun i N x => -Real.log (X.rat i N x) / X.V i) := by
  intro ε p
  have s := g.raw
  have late := ((growing s).const_mul_atTop (half_pos p)).eventually
    (eventually_ge_atTop (Real.log 2))
  filter_upwards [panel_area g _ (half_pos p),late] with i f l
  have t : Tendsto (offset X i) atTop (𝓝 0) := real_offset_limit (at_row g i) i
  filter_upwards [f,t.eventually (gt_mem_nhds (Real.exp_pos (-ε*X.V i)))] with N h k
  obtain ⟨E,m,a,b,z⟩ := h
  refine ⟨E,m,a,(sub_le_sub_left (half_le_self p.le) _).trans b,?_⟩
  intro x hx
  have j : x ∈ Icc X.lo X.hi := real_core_sub (at_row g i) (a hx)
  have v := zero_lt_one.trans_le (s.volume_one i)
  have w := unpad (raw_nonneg i N s j) v (g.wt.pos i) (g.wt.small i)
    (offset_pos X i N) k.le l (price_formula g i N j) (z x hx)
  have e := Real.log_le_log (Real.exp_pos _) w
  rw [Real.log_exp] at e
  exact (div_le_iff₀ v).mpr (by linarith)

theorem restore_offsets {P : ℕ → ℕ → Prop} {a b : ℕ}
    (h : ∀ᶠ i in atTop, ∀ᶠ N in atTop, P (a+i) (b+N)) :
    ∀ᶠ i in atTop, ∀ᶠ N in atTop, P i N := by
  obtain ⟨k,q⟩ := eventually_atTop.mp h
  refine eventually_atTop.mpr ⟨a+k,fun i hi => ?_⟩
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show a ≤ i by omega)
  obtain ⟨l,s⟩ := eventually_atTop.mp (q j (by omega))
  refine eventually_atTop.mpr ⟨b+l,fun N hN => ?_⟩
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le (show b ≤ N by omega)
  exact s n (by omega)

end SignedPressure

#print axioms SignedPressure.lower_panel
#print axioms SignedPressure.restore_offsets
