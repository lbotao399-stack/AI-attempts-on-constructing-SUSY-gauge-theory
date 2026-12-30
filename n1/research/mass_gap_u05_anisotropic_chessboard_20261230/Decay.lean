import StripBound.Summation

/-! Two spatial weights in the Schwartz seminorm control the full partition cost. -/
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
def gauges (r : ℕ) : Finset (ℕ × ℕ) :=
  ({0,8} : Finset ℕ) ×ˢ Finset.range (r+1)

def meter (J : Finset (ℕ × ℕ)) (f : Test) :=
  J.sup (schwartzSeminormFamily ℂ E4 ℂ) f

theorem meter_nonneg (J : Finset (ℕ × ℕ)) (f : Test) : 0 ≤ meter J f :=
  apply_nonneg _ _

theorem meter_le {J K : Finset (ℕ × ℕ)} (h : J ⊆ K) (f : Test) : meter J f ≤ meter K f :=
  (Finset.sup_mono h : J.sup (schwartzSeminormFamily ℂ E4 ℂ) ≤ K.sup _) f

theorem read_gauge (h : n ≤ r) (f : Test) {k : ℕ} (hk : k = 0 ∨ k = 8) :
    SchwartzMap.seminorm ℂ k n f ≤ meter (gauges r) f :=
  Finset.le_sup (f := schwartzSeminormFamily ℂ E4 ℂ) (b := (k,n))
    (Finset.mem_product.mpr ⟨by simpa using hk,Finset.mem_range.mpr (Nat.lt_succ_of_le h)⟩) f

def penalty (a : ℝ) := (3+1/a)^8

theorem penalty_pos {a : ℝ} (h : 0 < a) : 0 < penalty a := by unfold penalty;positivity

theorem index_distance (h : 0 < D.a₀)
    (p : x ∈ Metric.closedBall (gridVec D i) (2*D.a₀)) (j : Fin 4) :
    1 + |(i j : ℝ)| ≤ (3+1/D.a₀) * max 1 ‖x‖ := by
  have z := Metric.mem_closedBall.mp p
  rw [dist_eq_norm] at z
  have a := (PiLp.norm_apply_le (x-gridVec D i) j).trans z
  have b := PiLp.norm_apply_le x j
  have c : D.a₀ * |(i j : ℝ)| ≤ ‖x‖ + 2*D.a₀ := by
    have e := (norm_sub_le (x j) ((x-gridVec D i) j)).trans (add_le_add b a)
    rw [PiLp.sub_apply,sub_sub_cancel] at e
    change ‖D.a₀ * (i j:ℝ)‖ ≤ _ at e
    rwa [Real.norm_eq_abs,abs_mul,abs_of_pos h] at e
  rw [add_mul,one_div,inv_mul_eq_div]
  have d := (div_le_div_iff_of_pos_right h).mpr (le_max_right (1:ℝ) ‖x‖)
  have y : |(i j:ℝ)| - 2 ≤ ‖x‖/D.a₀ := (le_div_iff₀ h).mpr (by linarith)
  linarith [le_max_left (1:ℝ) ‖x‖]

theorem weight_distance (h : 0 < D.a₀)
    (p : x ∈ Metric.closedBall (gridVec D i) (2*D.a₀)) :
    loadAt i ≤ penalty D.a₀ * (max 1 ‖x‖)^8 := by
  refine (Finset.prod_le_prod (s := Finset.univ) (f := fun j => (1+|(i j:ℝ)|)^2)
    (fun j _ => sq_nonneg _) (fun j _ =>
      pow_le_pow_left₀ (by positivity) (index_distance h p j) 2)).trans_eq ?_
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin,← pow_mul]
  exact mul_pow _ _ 8

theorem weighted_derivative (h : 0 < D.a₀)
    (p : x ∈ Metric.closedBall (gridVec D i) (2*D.a₀)) (hn : n ≤ r) (f : Test) :
    ‖iteratedFDeriv ℝ n f x‖ ≤ penalty D.a₀ * meter (gauges r) f / loadAt i := by
  have g : (max 1 ‖x‖)^8 * ‖iteratedFDeriv ℝ n f x‖ ≤ meter (gauges r) f := by
    rcases le_total 1 ‖x‖ with e|e
    · rw [max_eq_right e]
      exact (SchwartzMap.le_seminorm ℂ 8 n f x).trans (read_gauge hn f (.inr rfl))
    rw [max_eq_left e,one_pow,one_mul]
    exact (SchwartzMap.norm_iteratedFDeriv_le_seminorm ℂ f n x).trans (read_gauge hn f (.inl rfl))
  rw [le_div_iff₀ (load_pos i),mul_comm]
  apply (mul_le_mul_of_nonneg_right (weight_distance h p) (norm_nonneg _)).trans
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left g (penalty_pos h).le

#print axioms StripBound.gauges
#print axioms StripBound.meter
#print axioms StripBound.meter_nonneg
#print axioms StripBound.meter_le
#print axioms StripBound.read_gauge
#print axioms StripBound.penalty
#print axioms StripBound.penalty_pos
#print axioms StripBound.index_distance
#print axioms StripBound.weight_distance
#print axioms StripBound.weighted_derivative

end StripBound
end
