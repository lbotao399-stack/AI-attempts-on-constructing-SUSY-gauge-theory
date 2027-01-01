import ChiralAlignment.Slots
import ChiralAlignment.Coordinates

/-! Evaluate the degree-six mass words in the ordered free generators. This map reads only the two undifferentiated gluino letters and does not identify the interacting fields. -/

noncomputable section

open Filter Topology Set Function
open LatticeGap LatticeGap.Xi LatticeDag.RingSplit LatticeDag.RingSplit.FreeModel
open Recon.Free Recon.Free.Tab
namespace ChiralAlignment

def spinLetter (a : Fin 3) : Fin 4 → Alg :=
  ![lam a (μ 0),lam a (μ 1),lamb a (μb 0),lamb a (μb 1)]

def assign : LatticeGap.Factor → Alg
  | (.gluino [] i,a) => spinLetter a i
  | _ => 0

def literal : Raw →ₐ[ℂ] Alg := FreeAlgebra.lift ℂ assign

theorem literal_slot (a : Fin 3) (j : Fin 4) :
    literal (MassScalar.slot a j) = spinLetter a j := by
  rw [literal,MassScalar.slot,FreeAlgebra.lift_ι_apply]
  rfl

theorem left_slot (a : Fin 3) :
    (1/2:ℂ) • literal (upper a) = -(lt 0 a (μ 0) * lt 0 a (μ 1)) := by
  rw [upper,map_sub,map_mul,map_mul,literal_slot,literal_slot]
  change (1/2:ℂ) • (lam a (μ 1) * lam a (μ 0) - lam a (μ 0) * lam a (μ 1)) = _
  have h : lam a (μ 1) * lam a (μ 0) = -(lam a (μ 0) * lam a (μ 1)) := od_od _ _
  rw [h,lt0,lt0]
  module

theorem right_slot (a : Fin 3) :
    (1/2:ℂ) • literal (lower a) = lt 1 a (μb 0) * lt 1 a (μb 1) := by
  rw [lower,map_sub,map_mul,map_mul,literal_slot,literal_slot]
  change (1/2:ℂ) • (lamb a (μb 0) * lamb a (μb 1) - lamb a (μb 1) * lamb a (μb 0)) = _
  have h : lamb a (μb 1) * lamb a (μb 0) = -(lamb a (μb 0) * lamb a (μb 1)) := od_od _ _
  rw [h,lt1,lt1]
  module

theorem literal_pair :
    literal plusRaw = -left ∧ literal (LatticeDag.Symmetry.refl (0 - 1) plusRaw) = right := by
  constructor
  · rw [raw_pair.1,map_smul,map_sum,Finset.smul_sum]
    simp only [left_slot,Finset.sum_neg_distrib,left,Tab.tw]
  · rw [raw_pair.2,map_smul,map_sum,Finset.smul_sum]
    simp only [right_slot,right,Tab.tw]

end ChiralAlignment

#print axioms ChiralAlignment.literal_slot
#print axioms ChiralAlignment.left_slot
#print axioms ChiralAlignment.right_slot
#print axioms ChiralAlignment.literal_pair
