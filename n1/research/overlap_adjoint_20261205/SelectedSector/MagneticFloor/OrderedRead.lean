import SelectedSector.OrderedSeries
import SelectedSector.BraSeries

/-! One ordered scalar functional for every word. The
norm control is on the individual factors, including on assignments
with no letters. Convergence is a conclusion. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped BigOperators ComplexConjugate
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {M B R : ℝ}

structure OrderedRead (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] (M B : ℝ) where
  A : Type
  [ring : NormedRing A]
  [alg : NormedAlgebra ℂ A]
  [unit : NormOneClass A]
  k : ℕ
  w : Fin k → ℝ
  pos : ∀ i, 0 ≤ w i
  budget : ∑ i, w i ≤ B
  read : ∀ n, (Fin n → Fin k) → A →L[ℂ] ℂ
  bound : ∀ n j, ‖read n j‖ ≤ M
  entry : ∀ n, (Fin n → Fin k) → Fin n → E →L[ℂ] A
  letter : ∀ n j i, ‖entry n j i‖ ≤ w (j i)

variable (p : OrderedRead E M B)

def OrderedRead.series : FormalMultilinearSeries ℂ E ℂ := by
  letI := p.ring
  letI := p.alg
  exact orderedSeries p.read p.entry

def OrderedRead.value (v : E) := ∑' n, p.series n (fun _ => v)

theorem OrderedRead.price (n : ℕ) : ‖p.series n‖ ≤ M * (B^n/(n.factorial:ℝ)) := by
  letI := p.ring
  letI := p.alg
  letI := p.unit
  have h : 0 ≤ M := (norm_nonneg _).trans (p.bound 0 Fin.elim0)
  exact ordered_series_price p.w p.read p.entry p.pos p.budget h p.bound p.letter n

theorem OrderedRead.converges (v : E) :
    HasSum (fun n => p.series n (fun _ => v)) (p.value v) := by
  apply Summable.hasSum
  apply Summable.of_norm_bounded _ ((bra_factorial (B * ‖v‖)).mul_left M).summable
  intro n
  refine ((p.series n).le_opNorm_mul_pow_of_le (pi_norm_const_le v)).trans ?_
  refine (mul_le_mul_of_nonneg_right (p.price n) (by positivity)).trans ?_
  rw [mul_pow]
  exact le_of_eq (by ring)

theorem OrderedRead.estimate {v : E} (hv : ‖v‖ ≤ R) :
    ‖p.value v‖ ≤ M * Real.exp (B*R) :=
  bra_bound ((norm_nonneg v).trans hv) hv p.price (p.converges v)

#print axioms XuGap.SelectedSector.OrderedRead
#print axioms XuGap.SelectedSector.OrderedRead.series
#print axioms XuGap.SelectedSector.OrderedRead.value
#print axioms XuGap.SelectedSector.OrderedRead.price
#print axioms XuGap.SelectedSector.OrderedRead.converges
#print axioms XuGap.SelectedSector.OrderedRead.estimate
end XuGap.SelectedSector
