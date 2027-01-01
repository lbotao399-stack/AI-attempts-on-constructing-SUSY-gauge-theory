import ChargeLimit.AnnRegion

/-! Exact radial integrals of the regularized error weights in dimension four. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Annulus

variable {i j : Fin 4} {R : ℝ} {x : Space}

def power (m : ℕ) (x : Space) := 1 / (max 1 ‖x‖)^m

lemma power_pos (m : ℕ) (x : Space) : 0 < power m x := by
  unfold power
  positivity

lemma power_cont (m : ℕ) : Continuous (power m) := by
  unfold power
  fun_prop (disch:=intro; positivity)

lemma power_int (m : ℕ) (R : ℝ) : IntegrableOn (power m) (closedBall 0 R) :=
  (power_cont m).continuousOn.integrableOn_compact (isCompact_closedBall _ _)

lemma power_split (hr : 1 ≤ R) (m : ℕ) :
    ∫ x in closedBall (0:Space) R, power m x =
      Real.pi ^ 2 / 2 + 2 * Real.pi ^ 2 * ∫ r in Icc (1:ℝ) R, r^3 * (1/r^m) := by
  have hs : closedBall (0:Space) R = ball 0 1 ∪ region R := by
    ext y
    simp only [mem_closedBall,mem_union,mem_ball,dist_zero_right,mem]
    grind
  have hd : Disjoint (ball (0:Space) 1) (region R) := by
    exact Set.disjoint_left.mpr fun x h e =>
      (not_lt_of_ge (mem.mp e).1) (by simpa using h)
  have h₀ : (∫ x in ball (0:Space) 1, power m x) = Real.pi^2/2 := by
    have he : (∫ x in ball (0:Space) 1, power m x) = ∫ _ in ball (0:Space) 1, (1:ℝ) := by
      refine setIntegral_congr_fun measurableSet_ball fun x h => ?_
      have hx : ‖x‖ < 1 := by simpa using h
      simp [power,max_eq_left hx.le]
    rw [he,setIntegral_const,volume_unit,smul_eq_mul,mul_one]
  have hi := power_int m R
  rw [hs] at hi ⊢
  rw [setIntegral_union hd (meas _) (hi.mono_set subset_union_left)
    (hi.mono_set subset_union_right),h₀,← integral_radial R (fun r => 1/r^m)]
  congr 1
  refine setIntegral_congr_fun (meas _) fun x h => ?_
  rw [power,max_eq_right (mem.mp h).1]

end ChargeLimit.Annulus
