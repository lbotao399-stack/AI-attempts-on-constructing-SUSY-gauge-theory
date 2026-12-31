import OrderedIndex.Twist

/-! A nonzero measurement at the first possible order, including the zero vacuum case. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators Matrix ComplexConjugate
open LatticeGap LatticeDag LatticeDag.Ordered
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure XuGap.OriginalMeasure.Occupied
open XuGap.Sprint01
namespace OrderedIndex

variable {n k : ℕ}

/-- One field for each tested row, multiplied in its given order. -/
def probe (f : Fin k → Test (Slot n)) : Obs n :=
  (List.ofFn (LatticeGap.row ∘ f)).prod

theorem probe_exterior (f : Fin k → Test (Slot n)) :
    exterior n (probe f) = blade f := by
  simp only [probe, map_list_prod, List.map_ofFn, blade, ExteriorAlgebra.ιMulti_apply,
    comp_def, exterior_row, gen]

theorem first_read (r : ActualU1FiniteRegulator) (U : r.gaugeConfig)
    (h : gaugeDensity r.beta U ≠ 0) (f : Fin k → Test r.slots)
    (hle : k ≤ modeCount r U) :
    berezin U 0 (order (probe f)) = fieldWord U 0 k f := by
  have a := leading_same r U h f hle
  rw [centered_phase, LinearMap.comp_apply, tilt_blade, map_smul, smul_eq_mul, phase_bare r] at a
  rw [ordered_polynomial, probe_exterior]
  exact mul_left_cancel₀ (pow_ne_zero _ (neg_ne_zero.mpr Complex.I_ne_zero)) a

theorem first_probe (r : ActualU1FiniteRegulator) (U : r.gaugeConfig)
    (h : gaugeDensity r.beta U ≠ 0) :
    ∃ f : Fin (modeCount r U) → Test r.slots, berezin U 0 (order (probe f)) ≠ 0 := by
  obtain ⟨f,hf⟩ := first_physical_source r U h
  exact ⟨f, by rw [first_read r U h f le_rfl]; exact hf⟩

theorem invariant_iff (r : ActualU1FiniteRegulator) (U : r.gaugeConfig)
    (h : gaugeDensity r.beta U ≠ 0) {z : ℂ} (hz : z ≠ 0) :
    (∀ P : Obs r.geometry.n, berezin U 0 (order (twist _ z P)) = berezin U 0 (order P)) ↔
      z ^ indexValue r U = 1 := by
  constructor
  · intro hv
    obtain ⟨f,hf⟩ := first_probe r U h
    apply mul_right_cancel₀ hf
    rw [one_mul, ← axial r U h hz, hv]
  · intro a P
    rw [axial r U h hz, a, one_mul]

end OrderedIndex

#print axioms OrderedIndex.probe_exterior
#print axioms OrderedIndex.first_read
#print axioms OrderedIndex.first_probe
#print axioms OrderedIndex.invariant_iff
