import VcStatements

/-!
# Holomorphic uniqueness from a short imaginary interval
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
namespace LorentzGerm
variable {T : Theory}

def it (t : ℝ) : ℂ := -(t:ℂ)*Complex.I

theorem it_norm (t : ℝ) : ‖it t‖ = |t| := by
  simp [it,norm_mul]

theorem it_add (x y : ℝ) : it (x+y) = it x + it y := by
  simp [it,neg_add,mul_add,add_mul,add_comm]

theorem uniqueness {δ : ℝ} (p : 0 < δ) {f g : ℂ → T.H}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 δ)) (hg : DifferentiableOn ℂ g (Metric.ball 0 δ))
    (e : ∀ t : ℝ, |t| < δ → f (it t) = g (it t)) : EqOn f g (Metric.ball 0 δ) := by
  apply (hf.analyticOnNhd Metric.isOpen_ball).eqOn_of_preconnected_of_frequently_eq
    (hg.analyticOnNhd Metric.isOpen_ball) (convex_ball _ _).isPreconnected (Metric.mem_ball_self p)
  let a := fun n : ℕ => (1 / ((n:ℝ)+1))
  have lim : Tendsto a atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have punctured : Tendsto (fun n => it (a n)) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n => ?_⟩
    · have c : Continuous it := by unfold it;fun_prop
      simpa [it,Function.comp_def] using (c.tendsto 0).comp lim
    · change it (a n) ≠ 0
      rw [← norm_pos_iff,it_norm]
      unfold a
      positivity
  apply punctured.frequently
  apply Eventually.frequently
  filter_upwards [lim (Metric.ball_mem_nhds _ p)] with n h
  apply e
  simpa [Metric.mem_ball,Real.dist_eq] using h

#print axioms LorentzGerm.it
#print axioms LorentzGerm.it_norm
#print axioms LorentzGerm.it_add
#print axioms LorentzGerm.uniqueness
end LorentzGerm
