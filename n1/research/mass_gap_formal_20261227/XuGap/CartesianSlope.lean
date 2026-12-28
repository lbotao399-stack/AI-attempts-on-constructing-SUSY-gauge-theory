import XuGap.CartesianPull

/-!
# Differentiation of all finite angular polynomials in uniform norm
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap

attribute [local instance] sphere_compact

variable {d m : ℕ} {f g : AngleTest}

variable {α : Type} (G : SphereFlows α) (i : α)

theorem anglePull_coord_diff (j : Fin 4) :
    DifferentiableAt ℝ (fun t => anglePull (G.rot i t) (angleCoord j)) 0 := by
  simp_rw [anglePull_coord]
  apply DifferentiableAt.sum
  intro k _
  have c := (EuclideanSpace.proj j : Momentum →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt 0
    (G.deriv i (euclidAxis k))
  exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 c).differentiableAt.smul_const
    (angleCoord k)

theorem anglePull_monomial_diff (σ : Fin m → Fin 4) :
    DifferentiableAt ℝ (fun t => anglePull (G.rot i t) (angleMonomial σ)) 0 := by
  induction m with
  | zero =>
    simp only [angleMonomial,Finset.univ_eq_empty,Finset.prod_empty,anglePull_one]
    exact differentiableAt_const _
  | succ m ih =>
    have e : angleMonomial σ = angleMonomial (fun j : Fin m => σ j.succ) * angleCoord (σ 0) := by
      simp only [angleMonomial,Fin.prod_univ_succ,mul_comm]
    simp_rw [e,anglePull_mul]
    exact (ih _).mul (anglePull_coord_diff G i _)

theorem cartesianSpan_diff (hf : f ∈ cartesianSpan d) :
    DifferentiableAt ℝ (fun t => anglePull (G.rot i t) f) 0 := by
  unfold cartesianSpan at hf
  induction hf using Submodule.span_induction with
  | mem _ he =>
    obtain ⟨a,rfl⟩ := he
    exact anglePull_monomial_diff _ _ a.2
  | zero => simp only [map_zero]; exact differentiableAt_const _
  | add _ _ _ _ a b => simp_rw [map_add]; exact a.add b
  | smul _ _ _ a => simp_rw [map_smul]; exact a.const_smul _

#print axioms XuGap.anglePull_coord_diff
#print axioms XuGap.anglePull_monomial_diff
#print axioms XuGap.cartesianSpan_diff

end XuGap
