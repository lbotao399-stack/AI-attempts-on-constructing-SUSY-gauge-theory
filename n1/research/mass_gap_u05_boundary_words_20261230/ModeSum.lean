import BoundaryWords.Split
import BoundaryWords.Summable

/-! Transfer a geometric mode estimate to the full signed double sum, independently of truncation depth. -/
noncomputable section
namespace BoundaryWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01
open LatticeGap hiding Good
open LatticeDag.Ordered LatticeDag.Exchange LatticeDag.Compact
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
variable {n : ℕ} [NeZero n] {P Q : Config n → Obs n} {B C : ℝ}
open XuGap.ActualU2GaugeMass XuGap.ActualU1GaugeContinuityU01
open TwistedVacuum PairedWords
open ThermalWords
open XuGap.ActualU1AdjointAlgebraU01 XuGap.ActualU1WilsonFrameU01
open XuGap.ActualU1BlockShiftU01 XuGap.ActualU1GaugeAdmissionU01
open XuGap.ActualMicroscopicRowsU01 LatticeDag.Periodic
variable {a μ : Fin 4} {x y : Site n} {d k : ℕ} {U V : Config n}
variable {u β s t : ℝ}
open scoped Classical ComplexOrder

omit [NeZero n] in
theorem modeSum_bound {F : ℕ → Config n → ℝ} (b : 0 ≤ B)
    (h : ∀ k, radius^k * |F k U| ≤ B) (d : ℕ) : |modeSum d F U| ≤ 16*B := by
  have w (i j : ℕ) : |weightMode i * weightMode j * F (Nat.dist i j) U| ≤
      |radicalCoeff i| * |radicalCoeff j| * B := by
    rw [abs_mul]
    refine le_trans (mul_le_mul_of_nonneg_right (weight_bound i j
      (show Nat.dist i j ≤ i+j by unfold Nat.dist; omega)) (abs_nonneg _)) ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (h _) (by positivity)
  rw [modeSum,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 4)]
  have q := weighted_bound (f:=fun i j => weightMode i * weightMode j * F (Nat.dist i j) U)
    b d w
  linarith

omit [NeZero n] in
theorem modeSum_sub (F G : ℕ → Config n → ℝ) (d : ℕ) (U : Config n) :
    modeSum d F U - modeSum d G U = modeSum d (fun k V => F k V - G k V) U := by
  simp only [modeSum,mul_sub,Finset.sum_sub_distrib]

omit [NeZero n] in
theorem bounded_average {F : ℕ → Config n → ℝ} (b : 0 ≤ B)
    (h : ∀ k, radius^k * |F k U| ≤ B) (hu : 0 ≤ u) (d : ℕ) :
    |u/2 * modeSum d F U| ≤ 8*u*B := by
  rw [abs_mul,abs_of_nonneg (show 0 ≤ u/2 by positivity)]
  exact (mul_le_mul_of_nonneg_left (modeSum_bound b h d) (by positivity : 0 ≤ u/2)).trans
    (le_of_eq (by ring))

#print axioms BoundaryWords.modeSum_bound
#print axioms BoundaryWords.modeSum_sub
#print axioms BoundaryWords.bounded_average

end BoundaryWords
end
