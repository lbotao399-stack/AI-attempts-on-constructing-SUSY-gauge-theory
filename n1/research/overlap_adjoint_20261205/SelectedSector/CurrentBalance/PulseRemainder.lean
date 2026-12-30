import SelectedSector.CurrentPulse

/-! Two fourth differences suffice. No bound is used for any mixed derivative. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped BigOperators ComplexConjugate
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000

variable {h C : ℝ} (hh : 0 ≤ h) (f : ℕ → ℝ → ℝ)
    (d : ∀ k < 4, ∀ y ∈ Icc 0 (8*h), HasDerivAt (f k) (f (k+1) y) y)
    (price : ∀ y ∈ Icc 0 (8*h), |f 4 y| ≤ C)

include hh d price in
theorem pulseAt_error {x : ℝ} (hx : x ∈ Icc 0 (4*h)) :
    |pulseAt h (f 0) x - f 0 x| ≤ C*h^4 := by
  have sub : Icc x (x+((4:ℕ):ℝ)*h) ⊆ Icc 0 (8*h) :=
    Icc_subset_Icc hx.1 (by push_cast; linarith only [hx.2])
  have b := finite_difference_bound (n:=4) (x:=x) hh f
    (fun k hk y hy => d k hk y (sub hy)) (fun y hy => by
      rw [Real.norm_eq_abs]
      exact price y (sub hy))
  rw [pulseAt_eq,sub_right_comm,sub_self,zero_sub,abs_neg]
  exact b

theorem pulseAt_sub (f g : ℝ → ℝ) (x : ℝ) :
    pulseAt h (fun y => f y - g y) x = pulseAt h f x - pulseAt h g x := by
  simp only [pulseAt,mul_sub,Finset.sum_sub_distrib]

include hh d price in
theorem pulse_remainder :
    |reflectedPulse h (f 0) - f 0 0| ≤ 16*C*h^4 := by
  have b {x : ℝ} := pulseAt_error (x:=x) hh f d price
  have q : |pulseAt h (fun y => pulseAt h (f 0) y - f 0 y) 0| ≤ 15*(C*h^4) := by
    refine pulseAt_price fun j => b ?_
    rw [zero_add]
    exact ⟨hh.trans (pulseTime_bounds hh j).1,(pulseTime_bounds hh j).2⟩
  rw [pulseAt_sub] at q
  exact (abs_sub_le _ (pulseAt h (f 0) 0) _).trans
    ((add_le_add q (b ⟨le_rfl,by positivity⟩)).trans_eq (by ring))

#print axioms XuGap.SelectedSector.pulseAt_error
#print axioms XuGap.SelectedSector.pulseAt_sub
#print axioms XuGap.SelectedSector.pulse_remainder
end XuGap.SelectedSector
