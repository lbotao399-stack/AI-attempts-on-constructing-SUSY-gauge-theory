import StripBound.Decay

/-! The derivative of the product vanishes off the mask. Inside the mask we sum the Leibniz bounds. -/
noncomputable section
namespace StripBound
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology GoT LatticeGap LatticeDag LatticeDag.BoundsSplit
open scoped ComplexConjugate
open MassLift
variable {tr : Trajectory} {D : Notes tr} {i : Fin 4 → ℤ} {x : E4} {n r : ℕ}
def cutCharge (D : Notes tr) (h : 0 < D.a₀) (r : ℕ) : ℝ :=
  cutBound h r * penalty D.a₀

theorem cutCharge_pos (D : Notes tr) (h : 0 < D.a₀) (r : ℕ) :
    0 < cutCharge D h r :=
  mul_pos (cut_pos _ _) (penalty_pos h)

theorem scaled_cut (h : 0 < D.a₀) (i : Fin 4 → ℤ) (r : ℕ) (f : Test) :
    gauge r (cut h (gridVec D i) f) ≤ cutCharge D h r * meter (gauges r) f / loadAt i := by
  let C := penalty D.a₀ * meter (gauges r) f / loadAt i
  let v := gridVec D i
  let b := shiftT v (tile h)
  let g := cut h v f
  have nonneg : 0 ≤ C := div_nonneg
    (mul_nonneg (penalty_pos h).le (meter_nonneg _ _)) (load_pos _).le
  rw [cutCharge,mul_assoc,mul_div_assoc]
  have fee := mul_nonneg (cut_pos h r).le nonneg
  refine Seminorm.finset_sup_apply_le fee (fun n hn => ?_)
  have hn' := Nat.le_of_lt_succ (Finset.mem_range.mp hn)
  refine SchwartzMap.seminorm_le_bound ℂ 0 n g fee (fun x => ?_)
  rw [pow_zero,one_mul]
  by_cases hz : iteratedFDeriv ℝ n g x = 0
  · rwa [hz,norm_zero]
  have hx : x ∈ Metric.closedBall v (2*D.a₀) :=
    cut_closed h v f (support_iteratedFDeriv_subset (𝕜 := ℝ) (f := (g : E4 → ℂ)) n hz)
  have u := norm_iteratedFDeriv_mul_le (b.smooth n) (f.smooth n) x (n := n) (by rfl)
  refine u.trans ?_
  have y := Finset.single_le_sum
    (s := Finset.range (r+1))
    (f := fun m => ∑ j ∈ Finset.range (m+1),
      (m.choose j : ℝ) * SchwartzMap.seminorm ℂ 0 j (tile h))
    (fun m _ => Finset.sum_nonneg fun j _ => cut_weights h m j) hn
  have z := mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_of_le zero_le_one y) nonneg
  apply le_trans _ z
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j _
  have a := (SchwartzMap.norm_iteratedFDeriv_le_seminorm ℂ b j x).trans
    (shiftT_norm v (tile h) j)
  have d : ‖iteratedFDeriv ℝ (n-j) f x‖ ≤ C :=
    weighted_derivative h hx ((Nat.sub_le n j).trans hn') f
  exact mul_le_mul (mul_le_mul_of_nonneg_left a (Nat.cast_nonneg _)) d (norm_nonneg _)
    (cut_weights h n j)

def totalCharge (D : Notes tr) (h : 0 < D.a₀) (r : ℕ) :=
  factorTotal^4 * cutCharge D h r

theorem totalCharge_pos (D : Notes tr) (h : 0 < D.a₀) (r : ℕ) : 0 < totalCharge D h r :=
  mul_pos (pow_pos factorTotal_pos _) (cutCharge_pos D h r)

theorem total_cut (h : 0 < D.a₀) (M r : ℕ) (f : Test) :
    (∑ i ∈ tiles M, gauge r (cut h (gridVec D (offset M i)) f)) ≤
      totalCharge D h r * meter (gauges r) f := by
  have a := mul_le_mul_of_nonneg_right (all_tiles M)
    (mul_nonneg (cutCharge_pos D h r).le (meter_nonneg (gauges r) f))
  rw [totalCharge,mul_assoc]
  apply le_trans _ a
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ =>
    (scaled_cut h (offset M i) r f).trans_eq (by ring)

#print axioms StripBound.cutCharge
#print axioms StripBound.cutCharge_pos
#print axioms StripBound.scaled_cut
#print axioms StripBound.totalCharge
#print axioms StripBound.totalCharge_pos
#print axioms StripBound.total_cut

end StripBound
end
