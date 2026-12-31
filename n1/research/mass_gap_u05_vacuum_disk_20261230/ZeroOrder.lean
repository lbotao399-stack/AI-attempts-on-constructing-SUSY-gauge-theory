import SeaDisk.NullRank
import SeaDisk.Parity
import SeaDisk.PhysicalCoefficients

/-! Sharp overlap nullity fixes the lowest mass order and all allowed parities on each active link configuration. -/
noncomputable section
namespace SeaDisk
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function
open scoped Matrix BigOperators ComplexConjugate
open XuGap.ActualFiniteSU2OverlapU01
open LatticeGap hiding Good
open LatticeDag.Ordered LatticeDag.Exchange LatticeDag.Compact
open BoundaryWords ThermalWords PairedWords TwistedVacuum
variable {n : ℕ} [NeZero n] {i j : ℕ} {T R : Obs n}
variable {f g : Slot n → ℂ} {w : List (Slot n)} {k l r : ℕ}
open Polynomial Finset
variable {U : Config n} {z : ℂ} {β : ℝ}
open MeasureTheory XuGap.OriginalMeasure
open scoped ComplexOrder
variable {tr : Trajectory} {a m t u v : ℝ} {d b N : ℕ} {M : ℕ → ℝ}

theorem active_density (he : Even n) (h : gaugeDensity β U ≠ 0) : density β U ≠ 0 := by
  intro e
  have t := density_fourth he h
  rw [e,zero_pow (by decide)] at t
  exact fourth_nonzero h t.symm

theorem lowest_order (he : Even n) (h : gaugeDensity β U ≠ 0) :
    2 * (density β U).natTrailingDegree = nullCount U := by
  have e := congrArg Polynomial.natTrailingDegree (density_fourth he h)
  rw [lowest_power (active_density he h),lowest_fourth h] at e
  omega

theorem rank_order (he : Even n) (h : gaugeDensity β U ≠ 0) :
    2 * (density β U).natTrailingDegree + (overlap U).rank = slotCount n := by
  rw [lowest_order he h,null_rank]

theorem active_order (β : ℝ) (U : Config n) (j : ℕ) :
    globalWeight β U j ≠ 0 ↔ (density β U).coeff j ≠ 0 := by
  rw [← density_order,jetAt]
  have t : (j.factorial:ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  simp [t]

theorem first_active (he : Even n) (h : gaugeDensity β U ≠ 0)
    (a : 2*j = nullCount U) : globalWeight β U j ≠ 0 := by
  rw [active_order,show j = (density β U).natTrailingDegree by
    have := lowest_order he h
    omega]
  exact coeff_natTrailingDegree_ne_zero.mpr (active_density he h)

theorem selection (he : Even n) (e : globalWeight β U j ≠ 0) :
    gaugeDensity β U ≠ 0 ∧ ∃ l : ℕ, 2*j = nullCount U + 4*l := by
  have h : gaugeDensity β U ≠ 0 := by
    intro g
    simp [globalWeight,g] at e
  refine ⟨h,?_⟩
  rw [active_order] at e
  have a := natTrailingDegree_le_of_ne_zero e
  have t := lowest_order he h
  obtain ⟨r,q⟩ := (density_mirror he h).parity e
  exact ⟨r - (density β U).natTrailingDegree,by omega⟩

#print axioms SeaDisk.active_density
#print axioms SeaDisk.lowest_order
#print axioms SeaDisk.rank_order
#print axioms SeaDisk.active_order
#print axioms SeaDisk.first_active
#print axioms SeaDisk.selection

end SeaDisk
end
