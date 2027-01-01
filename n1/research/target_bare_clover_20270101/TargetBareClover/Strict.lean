import TargetBareClover.Restriction
import TargetBareClover.Scalar

/-! With the actual Wilson weight and opposite seam, the mean square error of the literal forward and centered representatives is strictly positive at every finite scale considered here. -/

namespace TargetBareClover
open TargetReconstruction Paper
open TargetReconstruction.BareTurned
noncomputable section

open Filter
open scoped ComplexOrder Topology
variable {n : ℕ+} (x : Lattice n) (i j α : Fin 4)

def discrepancy (U : GaugeField (n*2)) : ℝ :=
  ∑ a : Fin 3, ‖first α a (back x (latticeField x U (.strength i j α) -
    bareField x U (strength i j α)))‖ ^ 2

theorem square (U : GaugeField (n*2)) :
    discrepancy x i j α U = ∑ a : Fin 3, ‖delta x i j a U‖ ^ 2 := by
  simp only [discrepancy,coefficient]

theorem strict (hn : 2 ≤ n.val) (ij : i < j) (β : ℝ) {c : SU2 → ℝ} (hc : IsCutoff c) :
    0 < expectation (N:=n) β c (fun U =>
      (discrepancy x i j α U : ℂ) • (1 : Grassmann n)) := by
  apply normalized_positive β hc
  · rw [show discrepancy x i j α = fun U => ∑ a, ‖delta x i j a U‖ ^ 2
       from funext (square x i j α)]
    exact continuous_finsetSum _ fun a _ => (delta_cont x i j a).norm.pow 2
  · exact fun U => Finset.sum_nonneg fun _ _ => sq_nonneg _
  · intro S hS
    obtain ⟨t,h,k⟩ := ((moves x i j).eventually (eventually_mem_set.mpr hS) |>.and
      (moves_ne x i j hn ij)).exists
    refine ⟨finePulse x i j (circle t),h,?_⟩
    rw [square]
    exact Finset.sum_pos' (fun a _ => sq_nonneg _)
      ⟨2,Finset.mem_univ _,pow_pos (norm_pos_iff.mpr k) _⟩

end
end TargetBareClover

#print axioms TargetBareClover.discrepancy
#print axioms TargetBareClover.square
#print axioms TargetBareClover.strict
