import XuGap.ActualOccupiedCellExponential
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000
noncomputable section
open scoped BigOperators
namespace XuGap

/-- Four-dimensional actual lifted cell displacement. -/
def occupiedCellNorm (z : Fin 4 → ℤ) : ℝ := ∑ i, (z i).natAbs

theorem occupiedCellNorm_nonnegative (z : Fin 4 → ℤ) : 0 ≤ occupiedCellNorm z := by
  unfold occupiedCellNorm
  positivity

/-- Exact uniform truncation bound on actual four-axis lifted cell sums. -/
theorem actualOccupiedCellExpMass (s : Finset (Fin 4 → ℤ)) (t : ℝ)
    (ht : 0 < t) (ht1 : t ≤ 1) :
    ∑ z ∈ s, Real.exp (-t*occupiedCellNorm z) ≤ (4/t)^4 := by
  classical
  let T := s.biUnion (fun z => Finset.univ.image z)
  have hs : s ⊆ Fintype.piFinset (fun _ : Fin 4 => T) := by
    intro z hz
    rw [Fintype.mem_piFinset]
    intro i
    exact Finset.mem_biUnion.mpr ⟨z,hz,Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
  calc
    _ ≤ ∑ z ∈ Fintype.piFinset (fun _ : Fin 4 => T),
        Real.exp (-t*occupiedCellNorm z) :=
      Finset.sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => (Real.exp_pos _).le)
    _ = ∑ z ∈ Fintype.piFinset (fun _ : Fin 4 => T),
        ∏ i, Real.exp (-t*((z i).natAbs:ℝ)) := by
      apply Finset.sum_congr rfl
      intro z _
      unfold occupiedCellNorm
      rw [Finset.mul_sum,Real.exp_sum]
    _ = ∏ i : Fin 4, ∑ j ∈ T, Real.exp (-t*(j.natAbs:ℝ)) :=
      Finset.sum_prod_piFinset (ι:=Fin 4) T (fun _ j => Real.exp (-t*(j.natAbs:ℝ)))
    _ ≤ ∏ _i : Fin 4, 4/t := by
      exact Finset.prod_le_prod (fun _ _ => Finset.sum_nonneg (fun _ _ => (Real.exp_pos _).le))
        (fun _ _ => actualOccupiedIntExpMass T t ht ht1)
    _ = _ := by simp [div_pow]

/-- The two length moments needed by the actual Curvature(2) norm
consume only half the analytic strip reserve. -/
theorem actualOccupiedCellMoment (s : Finset (Fin 4 → ℤ)) (t : ℝ)
    (ht : 0 < t) (ht1 : t ≤ 1) (j : ℕ) (hj : j ≤ 2) :
    ∑ z ∈ s, (1+occupiedCellNorm z)^j * Real.exp (-t*occupiedCellNorm z) ≤
      (5/t)^j * (8/t)^4 := by
  have hpoint (r : ℝ) (hr : 0 ≤ r) :
      (1+r)^j * Real.exp (-t*r) ≤ (5/t)^j * Real.exp (-(t/2)*r) := by
    have he : 1 + t*r/4 ≤ Real.exp (t*r/4) := by
      simpa [add_comm] using Real.add_one_le_exp (t*r/4)
    have hb : 1+r ≤ (5/t)*Real.exp (t*r/4) := by
      refine (show 1+r ≤ (5/t)*(1+t*r/4) by
        rw [div_mul_eq_mul_div]
        apply (le_div_iff₀ ht).mpr
        nlinarith [mul_nonneg hr (sub_nonneg.mpr ht1)]).trans
        (mul_le_mul_of_nonneg_left he (by positivity))
    have hjpow := pow_le_pow_left₀ (by positivity : 0≤1+r) hb j
    rw [mul_pow,←Real.exp_nat_mul] at hjpow
    have hm := mul_le_mul_of_nonneg_right hjpow (Real.exp_pos (-t*r)).le
    refine hm.trans ?_
    rw [mul_assoc,←Real.exp_add]
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    have hjr : (j:ℝ)≤2 := by exact_mod_cast hj
    nlinarith [mul_nonneg (sub_nonneg.mpr hjr) (mul_nonneg ht.le hr)]
  calc
    _ ≤ ∑ z ∈ s, (5/t)^j * Real.exp (-(t/2)*occupiedCellNorm z) := by
      exact Finset.sum_le_sum fun z _ => hpoint _ (occupiedCellNorm_nonnegative z)
    _ = (5/t)^j * ∑ z ∈ s, Real.exp (-(t/2)*occupiedCellNorm z) := by rw [Finset.mul_sum]
    _ ≤ (5/t)^j * (4/(t/2))^4 :=
      mul_le_mul_of_nonneg_left (actualOccupiedCellExpMass s (t/2) (by positivity)
        (by linarith)) (by positivity)
    _ = _ := by ring_nf

#print axioms occupiedCellNorm_nonnegative
#print axioms actualOccupiedCellExpMass
#print axioms actualOccupiedCellMoment
end XuGap
