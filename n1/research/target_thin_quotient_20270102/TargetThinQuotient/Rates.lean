import TargetThinQuotient.Cells

/-! Use the original exponents with epsilon equal to one hundredth. The dimension cancels even for nonintegral w. -/

namespace TargetThinQuotient
noncomputable section
open Filter Topology
variable {I B E : Type} [Fintype I] [NormedAddCommGroup B] [NormedSpace ℂ B]
    [SeminormedAddCommGroup E] [NormedSpace ℂ E] {v : I → B} {K δ κ : ℝ}
theorem rate_identity {M : ℝ} (m : 0 < M) (w A K P : ℝ) :
    (A * M ^ (4 : ℝ)) * ((1 + 2 * K) * P *
      (P * M ^ (-(w+1) + 8/100)) * (P * A * M ^ (w-4+1/100))) =
    (A ^ 2 * (1 + 2 * K)) * (P ^ 3 * M ^ (-(91/100 : ℝ))) := by
  have r : M ^ (4 : ℝ) * M ^ (-(w+1)+8/100) * M ^ (w-4+1/100) =
      M ^ (-(91/100 : ℝ)) := by
    rw [← Real.rpow_add m,← Real.rpow_add m]
    congr 1
    ring
  rw [←r]
  ring

theorem rate_bound {M A K P n : ℝ} (m : 0 < M) (a : 0 ≤ A) (k : 0 ≤ K)
    (p : 1 ≤ P) (g : n ≤ A * M ^ (4 : ℝ)) (w : ℝ) :
    n * ((1 + 2 * K * P) * (P * M ^ (-(w+1) + 8/100)) *
        (P * A * M ^ (w-4+1/100))) ≤
    (A ^ 2 * (1 + 2 * K)) * (P ^ 3 * M ^ (-(91/100 : ℝ))) := by
  have pn : 0 ≤ P := zero_le_one.trans p
  rw [← rate_identity m]
  refine mul_le_mul g ?_ (by positivity) (by positivity)
  have b : 1 + 2 * K * P ≤ (1 + 2 * K) * P := by linarith
  gcongr

end
end TargetThinQuotient

#print axioms TargetThinQuotient.rate_identity
#print axioms TargetThinQuotient.rate_bound
