import SelectedSector.BraSeries

/-! Choose the distinguished occurrence before summing.
The coefficient at degree zero is identical on the two trials. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped BigOperators ComplexConjugate
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {p : FormalMultilinearSeries ℂ E ℂ} {A B R : ℝ} {x y : E} {u v : ℂ}

theorem bra_price (A B R d : ℝ) :
    HasSum (fun n : ℕ => A * (B^n / (n.factorial:ℝ)) * n * R^(n-1) * d)
      (A*B*Real.exp (B*R)*d) := by
  rw [← hasSum_nat_add_iff' 1,Finset.sum_range_one]
  simp only [Nat.cast_zero,mul_zero,zero_mul,sub_zero,Nat.add_sub_cancel]
  convert ((bra_factorial (B*R)).mul_left (A*B)).mul_right d using 1
  funext n
  rw [mul_pow,Nat.factorial_succ,pow_succ]
  push_cast
  have hp : (0:ℝ) < (n.factorial:ℝ) := by positivity
  field_simp
  ring

theorem bra_difference (hR : 0 ≤ R) (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R)
    (h : ∀ n, ‖p n‖ ≤ A * (B^n / (n.factorial:ℝ)))
    (s : HasSum (fun n => p n fun _ => x) u) (t : HasSum (fun n => p n fun _ => y) v) :
    ‖u-v‖ ≤ A*B*Real.exp (B*R)*dist x y :=
  (s.sub t).norm_le_of_bounded (bra_price A B R _) (bra_insertion hR hx hy h)

#print axioms XuGap.SelectedSector.bra_price
#print axioms XuGap.SelectedSector.bra_difference
end XuGap.SelectedSector
