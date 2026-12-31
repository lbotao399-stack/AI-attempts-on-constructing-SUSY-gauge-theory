import BoundaryWords.Letters

/-! Restore the half-dimension power of the lattice spacing for a microscopic word before applying its renormalization coefficient. -/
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
open TwistedVacuum PairedWords ThermalWords
variable {n k r : ℕ} {P Q : Obs n} {m : ℝ}
open XuGap.ActualU1AdjointAlgebraU01 XuGap.ActualU1WilsonFrameU01
open XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualMicroscopicRowsU01
variable [NeZero n] {x y : Site n} {U : Config n} {a : ℝ}

def letterProduct (l : List Factor) : ℝ := (l.map fun f => letterSize f.1).prod

theorem letterProduct_nn (l : List Factor) : 0 ≤ letterProduct l := by
  induction l with
  | nil => simp [letterProduct]
  | cons f l ih => exact mul_nonneg (letterSize_nn _) ih

theorem word_bound (h : 0 < a) (U : Config n) (x : Site n) (l : List Factor) :
    weighted 1 (polyAt a U x (LatticeGap.word l)) ≤
      a ^ (-(wordWeight l:ℝ)/2) * letterProduct l := by
  induction l with
  | nil => simp [LatticeGap.word,wordWeight,letterProduct,weighted_one]
  | cons f l ih =>
    rw [LatticeGap.word,List.map_cons,List.prod_cons,map_mul]
    apply (weighted_mul _ _ _).trans
    have g : weighted 1 (polyAt a U x (FreeAlgebra.ι ℂ f)) ≤
        a ^ (-(f.1.weight:ℝ)/2) * letterSize f.1 := by
      rw [polyAt,FreeAlgebra.lift_ι_apply,weighted_scale,Complex.norm_real,Real.norm_of_nonneg
        (Real.rpow_nonneg h.le _)]
      exact mul_le_mul_of_nonneg_left (letter_bound _ _ _) (by positivity)
    apply (mul_le_mul g ih (weighted_pos _ _) (mul_nonneg (by positivity) (letterSize_nn _))).trans
    have e : wordWeight (f::l) = f.1.weight + wordWeight l := rfl
    rw [e,Nat.cast_add,neg_add,add_div,Real.rpow_add h,show letterProduct (f::l) = letterSize f.1 * letterProduct l from rfl]
    exact le_of_eq (by ring)

theorem ordered_word_bound (h : 0 < a) (p : 0 < m) (b : m ≤ 1)
    (U : Config n) (x : Site n) (l : List Factor) :
    weighted m (order (polyAt a U x (LatticeGap.word l))) ≤
      ((l.length.factorial:ℝ) * ((Real.sqrt m)⁻¹)^l.length) *
        (a ^ (-(wordWeight l:ℝ)/2) * letterProduct l) := by
  apply (order_cost p b (word_degree _ _ _ _)).trans
  rw [total_is_weight]
  exact mul_le_mul_of_nonneg_left (word_bound h _ _ _) (by positivity)

#print axioms BoundaryWords.letterProduct
#print axioms BoundaryWords.letterProduct_nn
#print axioms BoundaryWords.word_bound
#print axioms BoundaryWords.ordered_word_bound

end BoundaryWords
end
