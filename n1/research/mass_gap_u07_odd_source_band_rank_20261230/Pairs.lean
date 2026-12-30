import ObserverFour
import ParityRank.Trace

/-! Both quadratic costs are paid by the same signed complete four-slot sum. -/
noncomputable section
namespace ParityRank
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Matrix Finset PairObserver XuGap.ObserverRank
open scoped Matrix.L2OpNorm ComplexConjugate
variable {α ι : Type} [Fintype α] [Fintype ι]
  {A B : Matrix α ι ℂ} {Z Y X V : Matrix α α ℂ} {m : ℝ}

def channel (m : ℝ) (A : Matrix α ι ℂ) (i : α) : ℝ := m * ∑ l, ‖A i l‖^2

def paid (m : ℝ) (A B : Matrix α ι ℂ) (Z Y : Matrix α α ℂ) (i j : α) : ℝ :=
  complete (channel m A i) (channel m B j) (Z i j) (Y i j)

def budget (m : ℝ) (A B : Matrix α ι ℂ) (Z Y : Matrix α α ℂ) :=
  ∑ i, ∑ j, paid m A B Z Y i j

theorem channels (m : ℝ) (A : Matrix α ι ℂ) : ∑ i, channel m A i = m * size A := by
  simp only [channel,size_entries,mul_sum]

omit [Fintype α] in
theorem channel_pos (hm : 0 ≤ m) (A : Matrix α ι ℂ) (i : α) :
    0 ≤ channel m A i := by unfold channel; positivity

omit [Fintype α] in
theorem pay_sign (i j : α) :
    -pfFour (-(channel m A i : ℂ)) (Z i j) (Y i j)
      (-conj (Y i j)) (conj (Z i j)) (channel m B j) =
      (paid m A B Z Y i j : ℂ) :=
  complete_sign _ _ _ _

theorem simultaneous (m : ℝ) (A B : Matrix α ι ℂ) (Z Y : Matrix α α ℂ) :
    budget m A B Z Y = m^2 * (size A * size B) + size Z + size Y := by
  have h : ∑ i, ∑ j, channel m A i * channel m B j =
      m^2 * (size A * size B) := by
    simp only [← mul_sum,← sum_mul,channels]
    ring
  simp only [budget,paid,complete,sum_add_distrib,h]
  rw [size_entries Z,size_entries Y]

theorem pay_Z (m : ℝ) (A B : Matrix α ι ℂ) (Z Y : Matrix α α ℂ) :
    size Z ≤ budget m A B Z Y := by
  rw [simultaneous]
  exact le_add_of_le_of_nonneg
    (le_add_of_nonneg_left (mul_nonneg (sq_nonneg _) (mul_nonneg (size_nonneg _) (size_nonneg _))))
    (size_nonneg _)

theorem pay_rows (m : ℝ) (A B : Matrix α ι ℂ) (Z Y : Matrix α α ℂ) :
    m^2 * (size A * size B) ≤ budget m A B Z Y := by
  rw [simultaneous]
  exact (le_add_of_nonneg_right (size_nonneg Z)).trans (le_add_of_nonneg_right (size_nonneg Y))

#print axioms ParityRank.channel
#print axioms ParityRank.paid
#print axioms ParityRank.budget
#print axioms ParityRank.channels
#print axioms ParityRank.channel_pos
#print axioms ParityRank.pay_sign
#print axioms ParityRank.simultaneous
#print axioms ParityRank.pay_Z
#print axioms ParityRank.pay_rows

end ParityRank
end
