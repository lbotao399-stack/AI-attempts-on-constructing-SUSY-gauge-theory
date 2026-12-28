import XuGap.CrossedKernel

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure.Occupied

/-!
# Quaternionic partners in the physical slot order
-/

variable {n : ℕ}

def partner (u : Test (Slot n)) : Test (Slot n) :=
  (fun i => conj (u i)) ᵥ* liftSpin spinJ

theorem partner_slot (u : Test (Slot n)) (i : Slot n) :
    partner u ((slotSwap n).flip i) = conj (u i) * (slotSwap n).coeff i := by
  simp [partner,Matrix.vecMul,dotProduct,slot_entry]

theorem partner_twice (u : Test (Slot n)) : partner (partner u) = -u := by
  funext i
  let J := slotSwap n
  calc
    _ = partner (partner u) (J.flip (J.flip i)) := by rw [J.twice]
    _ = _ := by
      rw [partner_slot,partner_slot,map_mul,starRingEnd_self_apply,J.real,J.opposite,
        mul_assoc,mul_neg,J.square,mul_neg_one]
      rfl

theorem partner_neg (u : Test (Slot n)) : partner (-u) = -partner u := by
  funext i
  obtain ⟨j,rfl⟩ := (slotSwap n).flip.surjective i
  rw [partner_slot,Pi.neg_apply,Pi.neg_apply,partner_slot,map_neg,neg_mul]

theorem partner_dot (u v : Test (Slot n)) :
    partner u ⬝ᵥ partner v = conj (u ⬝ᵥ v) := by
  rw [dotProduct,← Equiv.sum_comp (slotSwap n).flip, dotProduct,map_sum]
  apply sum_congr rfl
  intro i _
  rw [partner_slot,partner_slot,map_mul,mul_mul_mul_comm,(slotSwap n).square,mul_one]

theorem partner_move {M : Op n} (hm : (slotSwap n).fixed M) (u : Test (Slot n)) :
    partner (u ᵥ* M) = partner u ᵥ* M := by
  funext j
  obtain ⟨j,rfl⟩ := (slotSwap n).flip.surjective j
  rw [partner_slot,Matrix.vecMul,Matrix.vecMul,dotProduct,dotProduct,
    map_sum,sum_mul]
  conv_rhs => rw [← Equiv.sum_comp (slotSwap n).flip]
  apply sum_congr rfl
  intro i _
  rw [map_mul,hm,partner_slot]
  calc
    _ = conj (u i) * (slotSwap n).coeff i *
      M ((slotSwap n).flip i) ((slotSwap n).flip j) *
        ((slotSwap n).coeff j * (slotSwap n).coeff j) := by ring
    _ = _ := by rw [(slotSwap n).square,mul_one]

theorem partner_real_smul (s : ℂ) (hs : conj s = s) (u : Test (Slot n)) :
    partner (s • u) = s • partner u := by
  funext i
  obtain ⟨j,rfl⟩ := (slotSwap n).flip.surjective i
  rw [partner_slot,Pi.smul_apply,Pi.smul_apply,partner_slot,smul_eq_mul,
    smul_eq_mul,map_mul,hs,mul_assoc]

structure Line (n : ℕ) where
  row : Test (Slot n)
  sign : ℂ
  square : sign * sign = 1
  real : conj sign = sign
  chiral : row ᵥ* chir = sign • row

theorem Line.mate (l : Line n) : partner l.row ᵥ* chir = l.sign • partner l.row := by
  have t : (slotSwap n).fixed chir := fixed_lift gradingSpin real_grading
  rw [← partner_move t,l.chiral,
    partner_real_smul l.sign l.real]

#print axioms XuGap.OriginalMeasure.Occupied.partner_slot
#print axioms XuGap.OriginalMeasure.Occupied.partner_twice
#print axioms XuGap.OriginalMeasure.Occupied.partner_neg
#print axioms XuGap.OriginalMeasure.Occupied.partner_dot
#print axioms XuGap.OriginalMeasure.Occupied.partner_move
#print axioms XuGap.OriginalMeasure.Occupied.partner_real_smul
#print axioms XuGap.OriginalMeasure.Occupied.Line.mate

end XuGap.OriginalMeasure.Occupied
