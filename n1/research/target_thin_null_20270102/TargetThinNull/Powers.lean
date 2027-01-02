import TargetThinNull.Responses

/-! The first term absorbs every fixed polynomial amplification. The second is the separate one-twentieth power paid by the renormalized defect. -/

namespace TargetThinNull
noncomputable section
open Matrix Paper TargetReconstruction TargetGenerationWords
open TargetThinQuotient TargetThinVolume Filter Topology
open scoped ComplexConjugate SchwartzMap ContDiff ComplexOrder
def meshCost (C K d x : ℝ) : ℝ :=
  C * (x ^ K * Real.exp (-d*x)) + C * x ^ (-(1/20 : ℝ))

theorem cost_zero (C K : ℝ) {d : ℝ} (hd : 0 < d) :
    Tendsto (meshCost C K d) atTop (𝓝 0) := by
  have r := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero K d hd).const_mul C
  have s := (tendsto_rpow_neg_atTop (show (0:ℝ) < 1/20 by norm_num)).const_mul C
  have t := r.add s
  rw [mul_zero,add_zero] at t
  exact t

theorem inverse_spacing {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+} {φ : ℕ → ℕ} {m : ℕ}
    (h : Tendsto (fun n => (N m n : ℝ)) atTop atTop)
    (a : StrictMono φ) (b : 0 < p m) :
    Tendsto (fun n => (N m (φ n) : ℝ) / p m) atTop atTop := by
  simp only [div_eq_mul_inv]
  exact (h.comp a.tendsto_atTop).atTop_mul_const (inv_pos.mpr b)

end
end TargetThinNull

#print axioms TargetThinNull.meshCost
#print axioms TargetThinNull.cost_zero
#print axioms TargetThinNull.inverse_spacing
