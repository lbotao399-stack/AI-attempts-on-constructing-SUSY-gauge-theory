import TargetContactJets.Support

/-! Complex linearity on compact smooth tests. The coefficient action and the finite symmetry average were allowed to be real linear. -/

namespace TargetContactJets
noncomputable section
open MeasureTheory Filter Topology
open scoped ContDiff
open TargetGradedClusters TargetPlaneJets
variable {ι : Type*} {d : ι → ℕ} {m : ℕ}
open Step16Joint
variable {n : ℕ}
theorem diagonal_add (u : Data d) (i : ι) (h : ℤ) {f g : Local (d i) → ℂ}
    (a : ContDiff ℝ ∞ f) (b : ContDiff ℝ ∞ g)
    (z : HasCompactSupport f) (w : HasCompactSupport g) :
    diagonal u i h (f+g) = diagonal u i h f + diagonal u i h g := by
  unfold diagonal
  rw [← integral_add (admissible u i h a z) (admissible u i h b w)]
  congr 1
  ext x
  unfold sample
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
  rw [iteratedFDeriv_add_apply (contDiff_infty.mp a k).contDiffAt
    (contDiff_infty.mp b k).contDiffAt,add_apply,mul_add]

theorem diagonal_smul (u : Data d) (i : ι) (h : ℤ) {f : Local (d i) → ℂ}
    (a : ContDiff ℝ ∞ f) (c : ℂ) :
    diagonal u i h (c • f) = c • diagonal u i h f := by
  unfold diagonal
  rw [← integral_smul]
  congr 1
  ext x
  unfold sample
  simp only [Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
  rw [iteratedFDeriv_const_smul_apply (contDiff_infty.mp a k).contDiffAt,
    smul_apply,mul_smul_comm]

end
end TargetContactJets

#print axioms TargetContactJets.diagonal_add
#print axioms TargetContactJets.diagonal_smul
