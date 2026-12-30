import PairObserver.Catalog

/-! Discarding a large graph factor costs the opposite parity. The tags are the original occupied subsets. -/
noncomputable section
namespace PairObserver
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Finset Matrix VacuumRank
open scoped Matrix.L2OpNorm
variable {L ι : Type} [Fintype L] [DecidableEq L] [Fintype ι] [DecidableEq ι]
  {K : Matrix ι ι ℂ} {p : Finset L → ℝ} {R m : ℝ}
variable (C : Catalog K p m R)

def total (p : Finset L → ℝ) (b : Bool) := ∑ I ∈ classOfSize L b, p I

def discard (p : Finset L → ℝ) (b : Bool) (a : Finset L → ℝ) (L₀ : ℝ) :=
  ∑ I ∈ classOfSize L b, if L₀ < a I then p I else 0

theorem total_pos (hp : ∀ I, 0 ≤ p I) (b : Bool) : 0 ≤ total p b :=
  sum_nonneg fun i _ => hp i

theorem discard_pos (hp : ∀ I, 0 ≤ p I) (b : Bool) (a : Finset L → ℝ) (L₀ : ℝ) :
    0 ≤ discard p b a L₀ := by
  apply sum_nonneg
  intro i _
  split
  · exact hp i
  exact le_rfl

theorem discard_le (hp : ∀ I, 0 ≤ p I) (b : Bool) (a : Finset L → ℝ) (L₀ : ℝ) :
    discard p b a L₀ ≤ total p b := by
  apply sum_le_sum
  intro i _
  split
  · exact le_rfl
  exact hp i

theorem markov (hp : ∀ I, 0 ≤ p I) (b : Bool) (a : Finset L → ℝ)
    {L₀ : ℝ} (t : 0 ≤ L₀) :
    L₀^2 * discard p b a L₀ ≤ ∑ I ∈ classOfSize L b, p I * (a I)^2 := by
  unfold discard
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  split
  · next h =>
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ t h.le 2) (hp i)
  rw [mul_zero]
  exact mul_nonneg (hp i) (sq_nonneg _)

def envelope (b : Bool) (p : Finset L → ℝ) (m R : ℝ) :=
  2 * m * total p b + 4 * R^2 * Fintype.card L * total p (!b)

theorem Catalog.tail (b : Bool) {L₀ : ℝ} (hl : 0 ≤ L₀) :
    m * L₀^2 * discard p b C.price L₀ ≤ envelope b p m R := by
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left (markov C.pos b _ hl) C.mass.le).trans (C.all b)

include C in
theorem Catalog.envelope_pos (b : Bool) : 0 ≤ envelope b p m R := by
  exact (mul_nonneg (mul_nonneg C.mass.le (sq_nonneg _)) (discard_pos C.pos b _ 1)).trans
    (C.tail b zero_le_one)

#print axioms PairObserver.total
#print axioms PairObserver.discard
#print axioms PairObserver.total_pos
#print axioms PairObserver.discard_pos
#print axioms PairObserver.discard_le
#print axioms PairObserver.markov
#print axioms PairObserver.envelope
#print axioms PairObserver.Catalog.tail
#print axioms PairObserver.Catalog.envelope_pos

end PairObserver
end
