import ChargeLimit.TreeHaarDensity

/-! A finite dimensional tube comparison for an arbitrary finite measure. Only ambient balls are scaled. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Laplace

variable {X A : Type} [MeasurableSpace X] [NormedAddCommGroup A]
  [NormedSpace ℝ A] [MeasurableSpace A] [BorelSpace A] [FiniteDimensional ℝ A]

variable {μ : Measure X} [IsFiniteMeasure μ] {f : X → A} {r R : ℝ} {a : A} {S T : Set X}

lemma tube (hf : Measurable f) (hs : MeasurableSet S) (ha : ∀ x ∈ S, dist (f x) a < R)
    (hb : ∀ y, μ (f ⁻¹' ball y r) ≤ μ T) (ν : Measure A) [ν.IsAddHaarMeasure] :
    ν (ball 0 r) * μ S ≤ μ T * ν (ball a (R+r)) := by
  let D : Set (X × A) := {z | dist z.2 (f z.1) < r}
  have hd : MeasurableSet D :=
    measurableSet_lt (measurable_snd.dist (hf.comp measurable_fst)) measurable_const
  let B := ball a (R+r)
  let m := μ.restrict S
  let n := ν.restrict B
  calc
    _ = ∫⁻ _x, ν (ball (0:A) r) ∂m := by
      rw [lintegral_const,Measure.restrict_apply_univ]
    _ = (m.prod n) D := by
      rw [Measure.prod_apply hd]
      refine lintegral_congr_ae ?_
      filter_upwards [ae_restrict_mem (μ:=μ) hs] with x hx
      change ν (ball 0 r) = ν.restrict B (ball (f x) r)
      have hi : ball (f x) r ⊆ B := by
        intro y hy
        change dist y a < R+r
        rw [add_comm]
        exact (dist_triangle y (f x) a).trans_lt (add_lt_add (mem_ball.mp hy) (ha x hx))
      rw [Measure.restrict_apply measurableSet_ball,inter_eq_self_of_subset_left hi,
        Measure.addHaar_ball_center ν (f x)]
    _ ≤ ∫⁻ _y, μ T ∂n := by
      rw [Measure.prod_apply_symm hd]
      apply lintegral_mono
      intro y
      refine le_trans (Measure.restrict_le_self _) ?_
      refine le_trans (measure_mono ?_) (hb y)
      intro x hx
      change dist y (f x) < r at hx
      exact mem_ball.mpr ((dist_comm _ _).trans_lt hx)
    _ = _ := by rw [lintegral_const,Measure.restrict_apply_univ]

lemma compare (hf : Measurable f) (hs : MeasurableSet S) (ha : ∀ x ∈ S, dist (f x) a < R)
    (hb : ∀ y, μ (f ⁻¹' ball y r) ≤ μ T) (hr : 0 < r) (hR : 0 < R) :
    μ.real S * r ^ Module.finrank ℝ A ≤ (R+r)^Module.finrank ℝ A * μ.real T := by
  let ν : Measure A := Measure.addHaar
  have h := tube hf hs ha hb ν
  have he := ENNReal.toReal_mono (ENNReal.mul_ne_top (measure_ne_top _ _) measure_ball_ne_top) h
  rw [ν.addHaar_ball_of_pos _ hr,ν.addHaar_ball_of_pos _ (add_pos hR hr)] at he
  simp only [ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity : 0 ≤ r^Module.finrank ℝ A),
    ENNReal.toReal_ofReal (by positivity : 0 ≤ (R+r)^Module.finrank ℝ A)] at he
  have hp : 0 < (ν (ball (0:A) 1)).toReal :=
    ENNReal.toReal_pos (measure_ball_pos ν _ one_pos).ne' measure_ball_ne_top
  simp only [measureReal_def]
  apply le_of_mul_le_mul_right _ hp
  simpa only [mul_comm,mul_left_comm,mul_assoc] using he

end ChargeLimit.Laplace
