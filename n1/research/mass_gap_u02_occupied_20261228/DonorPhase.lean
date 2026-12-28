import XuGap.FilledColumns
import XuGap.VolumeDescent

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure.Occupied

/-!
# Filled-line uniqueness with the physical donor normalization

Read the top raw coefficient, including when the empty coefficient
vanishes. The donor annihilates the complete uncentered column.
-/

attribute [local instance] slot_nonzero
variable {n : ℕ} [NeZero n] {P : Op n} {V W : Ket (Slot n)}

def donor (n : ℕ) [NeZero n] : Ket (Slot n) →ₗ[ℂ] ℂ where
  toFun V := V (volumeBra n)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem donor_apply (V : Ket (Slot n)) : donor n V = V (volumeBra n) := rfl

theorem donor_raw (f : Test (Slot n)) (V : Ket (Slot n)) :
    donor n (originalColumn n f V) = 0 := by
  rw [donor_apply,column_apply,volumeBra,raw_apply,← blade_snoc,blade_excess,
    map_zero,mul_zero]
  rw [Fintype.card_congr (slotOrder n),Fintype.card_fin]
  exact Nat.lt_succ_self _

theorem donor_original (e : Even n) (U : Config n) : donor n (original U) = 1 := packed_top U e

theorem donor_reference (e : Even n) : donor n (reference n) = 1 := by
  rw [donor_apply,reference,volumeBra,gaussian_blade,ordered_packed]
  have d : initialRows (packed n) (slotCount n) = fun j => basisRow (packed n j) := by
    funext i
    rw [initialRows,posAt_index]
  rw [d,top_word,packed_sign e]

omit [NeZero n] in
theorem Filled.restores (h : Filled P V) (p : Quaternionic P) : Restores V := by
  intro z
  refine ⟨z ᵥ* (Jslot n * (P-negChir n)),fun a => ?_⟩
  have t := DFunLike.congr_fun (h.contraction p z) a
  rw [slotY_apply,column_apply,neg_mul,← mul_neg] at t
  exact mul_left_cancel₀ Complex.I_ne_zero t

omit [NeZero n] in
theorem Filled.sub (h : Filled P V) (t : Filled P W) : Filled P (V-W) where
  empty f := by rw [map_sub,h.empty,t.empty,sub_self]
  full f := by rw [map_sub,h.full,t.full,sub_self]

omit [NeZero n] in
theorem Filled.scale (h : Filled P V) (c : ℂ) : Filled P (c • V) where
  empty f := by rw [map_smul,h.empty,smul_zero]
  full f := by rw [map_smul,h.full,smul_zero]

theorem Filled.unique (h : Filled P V) (t : Filled P W) (p : Quaternionic P)
    (eq : donor n V = donor n W) : V = W :=
  sub_eq_zero.mp (volume_vanish _ ((h.sub t).restores p)
    (by rw [LinearMap.sub_apply]; exact sub_eq_zero.mpr eq))

theorem Filled.line (h : Filled P V) (t : Filled P W) (p : Quaternionic P)
    (e : donor n W = 1) : V = donor n V • W :=
  h.unique (t.scale _) p (by rw [map_smul,e,smul_eq_mul,mul_one])

#print axioms XuGap.OriginalMeasure.Occupied.donor_apply
#print axioms XuGap.OriginalMeasure.Occupied.donor_raw
#print axioms XuGap.OriginalMeasure.Occupied.donor_original
#print axioms XuGap.OriginalMeasure.Occupied.donor_reference
#print axioms XuGap.OriginalMeasure.Occupied.Filled.restores
#print axioms XuGap.OriginalMeasure.Occupied.Filled.sub
#print axioms XuGap.OriginalMeasure.Occupied.Filled.scale
#print axioms XuGap.OriginalMeasure.Occupied.Filled.unique
#print axioms XuGap.OriginalMeasure.Occupied.Filled.line

end XuGap.OriginalMeasure.Occupied
