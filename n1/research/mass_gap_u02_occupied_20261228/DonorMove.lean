import XuGap.ParticleMoves
import XuGap.DonorPhase

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure.Occupied

/-!
# The donor's positive pair recursion

Its bra turns creation of a row into annihilation of the J-rotated
row. In particular it returns coefficient +1 on an ordered pair
(u, −J conjugate(u)) over a vacuum on those two modes.
-/

variable {n : ℕ} [NeZero n] (u : Test (Slot n)) (V : Ket (Slot n))

theorem donor_move : donor n (create n u V) = donor n (destroy n (u ᵥ* Jslot n) V) := by
  have t := donor_raw (u ᵥ* Jslot n) V
  rw [column_particles,Matrix.vecMul_vecMul,Jslot_sq,Matrix.vecMul_neg,Matrix.vecMul_one,
    map_neg,LinearMap.add_apply,LinearMap.neg_apply,map_add,map_neg,← sub_eq_add_neg,
    sub_eq_zero] at t
  exact t.symm

theorem pair_remove_donor (h : u ⬝ᵥ u = 1) (p : create n u V = 0) :
    donor n (destroy n (u ᵥ* Jslot n) (destroy n u V)) = donor n V := by
  rw [← donor_move,give_take,h,one_smul,p,map_zero,sub_zero]

omit [NeZero n] in
theorem partner_bar : conjugated (partner u) = u ᵥ* Jslot n := by
  change conjugated (conjugated u ᵥ* Jslot n) = _
  rw [conjugated_right,Jslot_real,conjugated_twice]

omit [NeZero n] in
theorem partner_unit (h : u ⬝ᵥ conjugated u = 1) :
    partner u ⬝ᵥ conjugated (partner u) = 1 := by
  have t : conjugated (partner u) = partner (conjugated u) := by
    change _ = conjugated (conjugated u) ᵥ* Jslot n
    rw [partner_bar,conjugated_twice]
  rw [t,partner_dot,h,map_one]

omit [NeZero n] in
theorem partner_orthogonal : partner u ⬝ᵥ conjugated u = 0 := by
  have t := skew_tests Jslot_t (conjugated u) (conjugated u)
  change (conjugated u ᵥ* Jslot n) ⬝ᵥ conjugated u = 0
  linear_combination t / 2

def occupyPair (u : Test (Slot n)) : Mode (Slot n) :=
  create n u * create n (partner u)

theorem occupyPair_donor (h : u ⬝ᵥ conjugated u = 1)
    (p : destroy n (conjugated (partner u)) V = 0) :
    donor n (occupyPair u V) = donor n V := by
  rw [occupyPair,Module.End.mul_apply,donor_move,← partner_bar,
    take_give,partner_unit u h,one_smul,p,map_zero,sub_zero]

theorem occupyPair_norm (h : u ⬝ᵥ conjugated u = 1)
    (p : destroy n (conjugated u) V = 0) (q : destroy n (conjugated (partner u)) V = 0) :
    fockForm (occupyPair u V) (occupyPair u V) = fockForm V V := by
  rw [occupyPair,Module.End.mul_apply,give_isometry u _ h,give_isometry _ _ (partner_unit u h) q]
  rw [take_give,partner_orthogonal,p,map_zero,zero_smul,sub_zero]

#print axioms XuGap.OriginalMeasure.Occupied.donor_move
#print axioms XuGap.OriginalMeasure.Occupied.pair_remove_donor
#print axioms XuGap.OriginalMeasure.Occupied.partner_bar
#print axioms XuGap.OriginalMeasure.Occupied.partner_unit
#print axioms XuGap.OriginalMeasure.Occupied.partner_orthogonal
#print axioms XuGap.OriginalMeasure.Occupied.occupyPair_donor
#print axioms XuGap.OriginalMeasure.Occupied.occupyPair_norm

end XuGap.OriginalMeasure.Occupied
