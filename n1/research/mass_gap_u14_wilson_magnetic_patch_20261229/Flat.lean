import WilsonPatch.Marked

/-!
# The independent vacuum patch and its nonsingular compression
-/
noncomputable section
namespace XuGap.MagneticGrid.WilsonPatch
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1550000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 190000
open Finset Submodule Module
open XuGap.MagneticFock947
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Op Config)
open scoped ComplexConjugate
variable {n m k : ℕ}
variable [NeZero n] {A : Config n} {B : ℝ} {d : Band A B} {Z : Reading d m}
open XuGap.ActualFiniteSU2OverlapU01 (charge pfaffianOrdered orderedMatrix slotCount polarity slack)
open scoped Matrix.L2OpNorm
variable {β : ℝ} {p : PatchChoice}

def flatReady (n : ℕ) := flatLate (fineCost*vacuumD) vacuumPath n

theorem flat_after : ∃ N, ∀ n : ℕ, N ≤ n → flatReady n := by
  obtain ⟨M,b⟩ := exists_nat_gt (flatPrice * (2*(fineCost*vacuumD)+vacuumPath+1))
  exact ⟨max M 8,fun _ h => ⟨by omega,mul_nonneg fine_nonneg vacuumD_pos.le,
    uniform_price.choose_spec.1.le,b.le.trans (Nat.cast_le.mpr (by omega))⟩⟩

theorem empty_point (h : twistedGauge β A ≠ 0)
    (g : flatReady n) (q : A ∈ patch 1 ((n:ℝ)⁻¹^2)) :
    flatVolume n ≤ emptyRead A ∧
      finrank ℂ (periodicSpace A) = 6*n^4 ∧
      (∀ u, ‖u‖ ≤ n*flatPrice*‖onFields (magneticOverlap A) u‖) ∧
      ∀ K r, doubleRead K r A = 0 := by
  let t := flat_loops.choose_spec.2 n A q
  let v := fineBand h vacuumD_pos.le t
  have eq : v.F = fineOccupied (seam A) 1 := fine_graph h vacuumD_pos.le t
  have z : VacuumFloor v := flat_gap g vacuum_path q v
  obtain ⟨_,Z,⟨o⟩⟩ := reading_exists v (flat_inj z) (fine_transport A)
  obtain ⟨_,a,f⟩ := plus_choice n
  obtain ⟨_,y,r⟩ := fine_choice A
  have rank := flat_rank z
  rw [eq] at rank
  refine ⟨?_,rank,?_,?_⟩
  · rw [emptyRead,f,r,←empty_norm_exact o rfl z a y]
    exact flat_det z Z
  · intro u
    rw [←dirac_eq,←eq]
    exact z u
  · intro K b
    by_contra nz
    have e := (fine_support K b A nz).1
    change finrank ℂ (periodicSpace A) = 6*n^4 at rank
    omega

theorem nonzero_pf (e : Even n) (h : twistedGauge β A ≠ 0)
    (g : flatReady n) (q : A ∈ patch 1 ((n:ℝ)⁻¹^2)) :
    0 < (pfaffianOrdered (slotCount n) (orderedMatrix (charge * magneticOverlap A))).re := by
  rw [←periodic_pfaffian e h]
  exact (flat_volume_pos _).trans_le (empty_point h g q).1

#print axioms XuGap.MagneticGrid.WilsonPatch.flatReady
#print axioms XuGap.MagneticGrid.WilsonPatch.flat_after
#print axioms XuGap.MagneticGrid.WilsonPatch.empty_point
#print axioms XuGap.MagneticGrid.WilsonPatch.nonzero_pf

end XuGap.MagneticGrid.WilsonPatch
