import LapClaim

/-!
# Division by an interior zero with a uniform bound on the original disc
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open Complex Metric
namespace LocalHankel
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

variable [CompleteSpace H] {f : ℂ → H} {R M : ℝ} {a z : ℂ}

theorem divide (p : 0 < R) (q : 0 ≤ M) (d : Differentiable ℂ f)
    (b : ∀ z : ℂ, ‖z‖ ≤ R → ‖f z‖ ≤ M) (w : ‖a‖ ≤ R/8) (e : f a = 0) :
    Differentiable ℂ (dslope f a) ∧
    ∀ z : ℂ, ‖z‖ ≤ R → ‖dslope f a z‖ ≤ M / (3*R/4) := by
  have df := differentiableOn_univ.mp
    ((Complex.differentiableOn_dslope (univ_mem (f := 𝓝 a))).mpr d.differentiableOn)
  refine ⟨df,?_⟩
  intro z h
  apply Complex.norm_le_of_forall_mem_frontier_norm_le
    (isBounded_ball (x := (0 : ℂ)) (r := R)) df.diffContOnCl
  · rw [frontier_ball _ p.ne']
    intro x hx
    have u : ‖x‖ = R := mem_sphere_zero_iff_norm.mp hx
    have l : 3*R/4 ≤ ‖x - a‖ := by linarith [norm_sub_norm_le x a]
    have xl : x ≠ a := by intro j;rw [j] at u;linarith
    rw [dslope_of_ne _ xl,slope_def_module,e,sub_zero,norm_smul,norm_inv,← div_eq_inv_mul]
    exact div_le_div₀ q (b x u.le) (by positivity) l
  · rw [closure_ball _ p.ne',mem_closedBall_zero_iff]
    exact h

#print axioms LocalHankel.divide
end LocalHankel
