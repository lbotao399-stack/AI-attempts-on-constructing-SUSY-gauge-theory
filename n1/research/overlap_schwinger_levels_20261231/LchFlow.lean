import LchClaim
import SliProj

/-!
# Positive separation acts by the heat operator on the entire two-field vector
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState SectorSpectrum SectorValue ChiralValues
open LatticeGap LatticeDag LatticeDag.FieldNodes LatticeDag.Sectors ReconstructedSectors Module
namespace LevelReadings

open SmoothProfiles
open scoped BigOperators
open Function
variable {r d : ℝ} {w : Window} {m n k : ℕ}
variable {S : Schwinger} {G : Points} {o : Ops}
open Recon
variable {M : Mixture} {κ : ℝ → Test} {s : ℝ}
variable {T : Theory}
variable {A : ∀ k, (Fin k → T.L) → (Fin k → Fin 4 → ℂ) → T.U.smooth}

theorem slide (r d t : ℝ) (x y : PointProfiles.Site) :
    upAll (r*t) (euclid (PointProfiles.second r d x y)) =
      euclid (PointProfiles.second r (d+t) x y) := by
  rw [PointProfiles.second_euclid,PointProfiles.second_euclid]
  funext i μ
  refine Fin.cases ?_ (fun j => ?_) i <;>
    simp only [PointProfiles.pair,upAll,Fin.cons_zero,Fin.cons_succ,Recon.up] <;>
    split <;> push_cast <;> ring

theorem block_heat (b : Core T) (hk : IsHeat κ) (a : PointField T κ A) (hr : 0 < r)
    (hd : w.hi < d) (hs : 0 < s) (W V : T.L) (x y : E4) :
    Band.smear T.U (κ (r*s)) (block A r d w W V x y) = block A r (d+s) w W V x y := by
  unfold SmoothProfiles.block PointProfiles.pairVector
  rw [map_smul,Recon.Pairing.heatPoints b hk a _ (positive_tube hr hd x y) (mul_pos hr hs),
    slide,sub_add_eq_add_sub]

theorem packets_heat (b : Core T) (hk : IsHeat κ) (a : PointField T κ A) (hr : 0 < r)
    (hd : w.hi < d) (hs : 0 < s) (P : Fin m → Probe w) (W V : T.L) :
    Band.smear T.U (κ (r*s)) (packets A P r d W V) = packets A P r (d+s) W V := by
  have h := (heat_laws T.U b.spectrum κ hk).2 (r*s) (mul_pos hr hs)
  unfold Recon.heat at h
  rw [packets,packets,map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  refine ext_inner_left ℂ fun u => ?_
  rw [← h,assemble_right (P j) (block_cont a hr hd W V),
    assemble_right (P j) (block_cont a hr (hd.trans (lt_add_of_pos_right d hs)) W V)]
  simp only [h,block_heat b hk a hr hd hs]

#print axioms LevelReadings.slide
#print axioms LevelReadings.block_heat
#print axioms LevelReadings.packets_heat
end LevelReadings
