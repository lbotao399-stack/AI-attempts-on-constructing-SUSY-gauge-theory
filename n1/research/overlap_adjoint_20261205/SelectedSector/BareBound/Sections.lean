import BareBound.EverySection

/-! Keep the restored rows and the same retained field for every section, in both orders of integration. -/
namespace XuGap.BareBound
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 MeasureTheory
open scoped Matrix Matrix.Norms.L2Operator
variable {l p k : ℕ} [NeZero l] [NeZero p]
    (σ : Site p → Equiv.Perm (Fin 4)) (odd : l = 2*(l/2)+1)
    (β m : ℝ) (F : Config (l*p) → Fin k → Slot (l*p) → ℂ)
open TreePaths (edges slice haar retained)

open WeightedTree (reading restore restore_measurable)
variable {B : Fin k → ℝ} (hF : ∀ i j, Measurable (fun A => F A i j))
    (b : ∀ A i j, ‖F A i j‖ ≤ B i)
    (d : ∀ A : Config (l*p), ‖majoranaMatrix A m‖ ≤ max 1 |m|)

include odd hF b d in
theorem fixed_tree (t : edges σ l → SU2) :
    Integrable (fun v => reading β m σ F (t,v)) (haar (retained (edges σ l))) := by
  haveI := TreePaths.probability (retained (edges σ l))
  simp_rw [WeightedTree.evaluate β m σ odd]
  exact everywhere β m F (fun v => restore σ l (t,v))
    ((restore_measurable σ l).comp (measurable_const.prodMk measurable_id)) hF b d

include odd hF b d in
theorem fixed_retained (v : retained (edges σ l) → SU2) :
    Integrable (fun t => reading β m σ F (t,v)) (haar (edges σ l)) := by
  haveI := TreePaths.probability (edges σ l)
  simp_rw [WeightedTree.evaluate β m σ odd]
  exact everywhere β m F (fun t => restore σ l (t,v))
    ((restore_measurable σ l).comp (measurable_id.prodMk measurable_const)) hF b d

include odd hF b d in
theorem both :
    Integrable (reading β m σ F) (WeightedTree.law σ l) ∧
    numerator β m k F = (∫ t, ∫ v, reading β m σ F (t,v)
      ∂haar (retained (edges σ l)) ∂haar (edges σ l)) ∧
    numerator β m k F = (∫ v, ∫ t, reading β m σ F (t,v)
      ∂haar (edges σ l) ∂haar (retained (edges σ l))) := by
  haveI := TreePaths.probability (edges σ l)
  haveI := TreePaths.probability (retained (edges σ l))
  have e := WeightedTree.numerator_exact β m σ odd F
  have a := e.1.mp (bounded β m F hF b d)
  exact ⟨a,e.2.trans (integral_prod _ a),e.2.trans (integral_prod_symm _ a)⟩

end
end XuGap.BareBound
#print axioms XuGap.BareBound.fixed_tree
#print axioms XuGap.BareBound.fixed_retained
#print axioms XuGap.BareBound.both
