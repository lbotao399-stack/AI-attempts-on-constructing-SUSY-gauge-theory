import XuGap.WardMassOrderSlot

/-!
# Quadratic loss and its comparison with the opposite tilt
-/

noncomputable section
open scoped BigOperators
open XuGap.WardResolvent
namespace XuGap.WardMassOrder

variable {I : Type*} [Fintype I]

def row (x : I → ℝ) := ∏ i, (1 + x i)
def drive (x : I → ℝ) := (∑ i, x i)/4
def drag (x : I → ℝ) := (∑ i, x i ^ 2)/32

theorem reverse_drive (x : I → ℝ) : drive (-x) = -drive x := by
  simp [drive, Finset.sum_neg_distrib,neg_div]

theorem drive_le {x : I → ℝ} (hx : ∀ i, |x i| ≤ 1/2) :
    row x * Real.exp (-drive x) ^ 4 ≤ Real.exp (-drag x) ^ 4 := by
  have h := Finset.prod_le_prod (s := Finset.univ)
    (f := fun i => (1 + x i)*Real.exp (-(x i))) (g := fun i => Real.exp (-(x i ^ 2)/8))
    (fun i _ => mul_nonneg (by linarith [(abs_le.mp (hx i)).1]) (Real.exp_pos _).le)
    (fun i _ => slot_gain (by linarith [(abs_le.mp (hx i)).1])
      (by linarith [(abs_le.mp (hx i)).2]))
  rw [Finset.prod_mul_distrib, ← Real.exp_sum, ← Real.exp_sum, Finset.sum_neg_distrib,
    ← Finset.sum_div, Finset.sum_neg_distrib] at h
  rw [row, ← Real.exp_nat_mul, ← Real.exp_nat_mul, drive, drag]
  convert h using 2 <;> norm_num <;> ring

theorem drag_le {x : I → ℝ} (hx : ∀ i, |x i| ≤ 1/2) :
    Real.exp (-drag x) ^ 64 ≤ row x * row (-x) := by
  have h := Finset.prod_le_prod (s := Finset.univ)
    (f := fun i => Real.exp (-(x i ^ 2)/8)^16) (g := fun i => 1 - x i ^ 2)
    (fun _ _ => by positivity)
    (fun i _ => slot_pair (by nlinarith [sq_abs (x i),hx i,abs_nonneg (x i)]))
  rw [Finset.prod_pow, ← Real.exp_sum, ← Finset.sum_div,
    Finset.sum_neg_distrib] at h
  rw [row,row,← Finset.prod_mul_distrib]
  refine le_trans ?_ (h.trans_eq (Finset.prod_congr rfl ?_))
  · rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, drag]
    apply le_of_eq
    congr 1
    norm_num
    ring
  · intro i _
    simp only [Pi.neg_apply]
    ring

#print axioms XuGap.WardMassOrder.row
#print axioms XuGap.WardMassOrder.drive
#print axioms XuGap.WardMassOrder.drag
#print axioms XuGap.WardMassOrder.reverse_drive
#print axioms XuGap.WardMassOrder.drive_le
#print axioms XuGap.WardMassOrder.drag_le

end XuGap.WardMassOrder
