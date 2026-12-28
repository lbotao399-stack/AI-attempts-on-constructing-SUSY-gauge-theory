import FineOrder
import XuGap.OccupiedCharacteristic

/-!
# Identification with the ordered magnetic Gaussian by the highest coefficient
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators ComplexConjugate Matrix
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 210000
set_option maxRecDepth 6000

open Finset
open XuGap.ActualFiniteSU2OverlapU01 (Config Site Slot Op SU2 Mat2 advance fundamental plaquette
  adjColor collar plaquetteWeight gammaSpin gradingSpin chir liftSpin polarity slack charge spinJ orderedMatrix orderedWord pfaffianOrdered slotCount)
open XuGap.ActualU1GaugeAdmissionU01 (plaquetteGroup plaquette_group_matrix collar_chord_lt)
open XuGap.ActualU1AdjointAlgebraU01 (adMatrix adjoint_mul adjoint_inverse adjoint_unitaryL
  adjoint_unitaryR)
variable {n : ℕ} {β : ℝ} {A : Config n}
open XuGap.OriginalMeasure
open XuGap.OriginalMeasure.Occupied
variable {P : Op n} {V : Ket (Slot n)} {m : ℕ}
variable {l b r : List (Fields n)} {u : Fields n}
variable [NeZero n] (e : Even n) (h : twistedGauge β A ≠ 0) (t : EmptyState V)
attribute [local instance] slot_nonzero

include e in
theorem ordered_top (M : Op n) : donor n (gaussian M) = 1 := by
  rw [donor_apply,volumeBra,gaussian_blade,ordered_packed]
  have d : initialRows (packed n) (slotCount n) = fun j => basisRow (packed n j) := by
    funext i
    rw [initialRows,posAt_index]
  rw [d,top_word,packed_sign e]

theorem magnetic_factor (A : Config n) :
    Jslot n * (fineOccupied (seam A) 1 - negChir n) = -(charge * magneticOverlap A) := by
  rw [fine_blocks,add_sub_cancel_left,charge_factor,neg_mul,neg_mul,neg_neg,mul_assoc]
  rfl

include h in
theorem magnetic_remove (a : Filled (fineOccupied (seam A) 1) V)
    (z : Test (Slot n)) (u : Bra (Slot n)) :
    V (remove z u) = V (raw (z ᵥ* (charge * magneticOverlap A)) u) := by
  have b := DFunLike.congr_fun (a.contraction (fine_projection h) z) u
  rw [magnetic_factor,Matrix.vecMul_neg,slotY_apply,column_apply,map_neg,LinearMap.neg_apply,
    map_neg,neg_mul_neg] at b
  exact mul_left_cancel₀ Complex.I_ne_zero b

include e h in
theorem magnetic_unique (a : Filled (fineOccupied (seam A) 1) V) (b : donor n V = 1) :
    V = gaussian (charge * magneticOverlap A) := by
  apply sub_eq_zero.mp
  refine Occupied.volume_vanish _ ?_ ?_
  · intro z
    refine ⟨-(z ᵥ* (charge * magneticOverlap A)),fun u => ?_⟩
    rw [LinearMap.sub_apply,magnetic_remove h a,
      ←gaussian_contact _ (magnetic_skew h),map_neg,LinearMap.neg_apply,map_neg,neg_neg]
    rfl
  change donor n (V - gaussian (charge * magneticOverlap A)) = 0
  rw [map_sub,b,ordered_top e,sub_self]

def originals (l : List (Fields n)) (V : Ket (Slot n)) :=
  particleWord (l.map (flatten n)) V

include e h t in
theorem magnetic_packed (z : Roster (periodicSpace A) m) :
    originals (List.ofFn z.v) V = gaussian (charge * magneticOverlap A) := by
  obtain ⟨s,p,q⟩ := roster_pair (fine_projection h) z
  rw [originals,←q]
  exact magnetic_unique e h (paired_filled p t) (paired_donor p.frame t)

include e t in
theorem plus_packed (z : Roster (physicalPlus n) m) :
    originals (List.ofFn z.v) V = Occupied.reference n := by
  revert z
  rw [plus_occupied]
  intro z
  obtain ⟨s,p,q⟩ := roster_pair pos_quat z
  rw [originals,←q]
  exact wedge_reference e p t

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.ordered_top
#print axioms XuGap.MagneticGrid.magnetic_factor
#print axioms XuGap.MagneticGrid.magnetic_remove
#print axioms XuGap.MagneticGrid.magnetic_unique
#print axioms XuGap.MagneticGrid.magnetic_packed
#print axioms XuGap.MagneticGrid.plus_packed
