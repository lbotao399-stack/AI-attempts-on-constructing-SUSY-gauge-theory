import Su2Joint.Euler
import Su2Joint.Reference

/-! The relative density gives the same ordered ket on the full exterior algebra, including saturated observables at zero mass. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace XuGap.Su2Construction.Joint
open XuGap.Su2Construction.Block
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open OriginalMeasure OriginalMeasure.Occupied WardGram
attribute [local instance] slot_nonzero
set_option maxHeartbeats 1100000
set_option maxRecDepth 4400

variable {n l : ℕ}

open CliffordAlgebra

variable [NeZero n]

theorem reference_left (e : Even n) : equation ((2:ℂ) • (charge:Op n)) (reference n) := by
  intro i p
  have he := gaussian_contract 2 (Pi.single i 1) (involute p)
  rw [raw_apply,Matrix.single_vecMul,one_smul,last_letter,involute_involute,
    Complex.ofReal_ofNat] at he
  have hd := delete_right (involute p) (coordinate i)
  rw [involute_involute,← coordinate_pairing] at hd
  rw [reference_ordered e,reference_ordered e,he,← coordinate_pairing,hd,map_neg,
    mul_neg,neg_neg]
  rfl

def weighted (A : Op n) : Ket (Slot n) :=
  ((2:ℂ)^(6*n^4)) • ((reference n).comp (LinearMap.mulRight ℂ (weight A)))

omit [NeZero n] in
theorem weighted_read (A : Op n) (p : Bra (Slot n)) :
    weighted A p = (2:ℂ)^(6*n^4) * reference n (p * weight A) := rfl

theorem weighted_left (e : Even n) (A : Op n) (h : Aᵀ = -A) :
    equation ((2:ℂ) • (charge:Op n) + A) (weighted A) := by
  intro i p
  have hg : gen (((2:ℂ) • (charge:Op n) + A) i) =
      gen (((2:ℂ) • (charge:Op n)) i) + gen (A i) :=
    map_add (ExteriorAlgebra.ι ℂ) _ _
  rw [weighted_read,weighted_read,hg,add_mul,add_mul,mul_assoc,mul_assoc,map_add,
    reference_left e i,delete_product,delete_weight A h i,← mul_assoc (involute p),
    last_letter _ (involute p),involute_involute,mul_assoc,map_add]
  ring

theorem saturated (N : ℕ) (A B : Matrix (Fin N) (Fin N) ℂ) (f : Fin N → Fin N → ℂ) :
    orderedWord N N A f = orderedWord N N B f := by
  have hz : IsEmpty (Fin ((N-N)/2)) := by
    rw [Nat.sub_self,Nat.zero_div]
    infer_instance
  have hp (v : Fin ((N-N)/2) → ℂ) : ∏ j, v j = 1 := by
    rw [Finset.univ_eq_empty,Finset.prod_empty]
  simp only [orderedWord,hp]

theorem weighted_top (e : Even n) (A : Op n) (U : Config n) (m : ℝ)
    (f : Fin (slotCount n) → Test (Slot n)) :
    weighted A (blade f) = fieldKet U m (blade f) := by
  rw [weighted_read,weight,top_fixed,reference_ordered e,← mul_assoc,← mul_pow,
    mul_inv_cancel₀ (by norm_num : (2:ℂ) ≠ 0),one_pow,one_mul,gaussian_read,field_read,fieldWord]
  apply saturated

def difference (U : Config n) (m : ℝ) := majoranaMatrix U m - (2:ℂ) • charge

theorem original (e : Even n) {β : ℝ} {U : Config n} (h : gaugeDensity β U ≠ 0) (m : ℝ) :
    weighted (difference U m) = fieldKet U m := by
  have hd : (difference U m)ᵀ = -(difference U m) := by
    rw [difference,Matrix.transpose_sub,Matrix.transpose_smul,physical_skew h,contact_transpose,
      smul_neg,neg_sub_neg,neg_sub]
  have hf := weighted_left e _ hd
  rw [show (2:ℂ) • charge + difference U m = majoranaMatrix U m from
    add_sub_cancel _ _] at hf
  exact unique _ _ _ hf (left_equation h m) (weighted_top e _ U m)

end XuGap.Su2Construction.Joint
end
