import RimClaim

/-!
# No atom at the edge forces vanishing of the scaled readout
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ENNReal
namespace GoT.SlowEdge
variable {T : Theory}

theorem bound {e t u : ℝ} (ht : 0 ≤ t) (hu : e < u) :
    ‖Real.exp (-(t * (u - e)))‖ ≤ 1 := by
  rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),Real.exp_le_one_iff]
  exact neg_nonpos.mpr (mul_nonneg ht (sub_nonneg.mpr hu.le))

theorem finite_read {ν : Measure ℝ} [IsFiniteMeasure ν] {e t : ℝ}
    (ht : 0 ≤ t) (ha : ∀ᵐ u ∂ν, e < u) :
    Integrable (fun u => Real.exp (-(t*(u-e)))) ν := by
  apply (integrable_const (1:ℝ)).mono' (by apply Continuous.aestronglyMeasurable; fun_prop)
  exact ha.mono fun _ h => bound ht h

theorem fade {ν : Measure ℝ} [IsFiniteMeasure ν] {e : ℝ} (ha : ∀ᵐ u ∂ν, e < u) :
    Tendsto (read ν e) atTop (𝓝 0) := by
  have d := tendsto_integral_filter_of_dominated_convergence
    (μ := ν) (l := (atTop : Filter ℝ)) (F := fun t u => Real.exp (-(t*(u-e))))
    (f := fun _ => (0:ℝ)) (fun _ => (1:ℝ))
    (Eventually.of_forall fun t => by apply Continuous.aestronglyMeasurable; fun_prop)
    ((eventually_ge_atTop 0).mono fun _ ht => ha.mono fun _ hu => bound ht hu)
    (integrable_const (1:ℝ))
    (ha.mono fun u hu => Real.tendsto_exp_atBot.comp
      (tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_mul_const (sub_pos.mpr hu))))
  simpa [read] using d

#print axioms GoT.SlowEdge.bound
#print axioms GoT.SlowEdge.finite_read
#print axioms GoT.SlowEdge.fade
end GoT.SlowEdge
