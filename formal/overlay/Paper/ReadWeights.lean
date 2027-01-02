import Paper.Readings
import Paper.Reweight

/-! # An exact comparison using only the variables in the target fields

The two gauge integrals are over the same fibres. The smooth gauge
marginal may vanish, in which case the sharp one vanishes as well.
The denominator in the final equality is the integrated vacuum. -/

namespace Paper.Readings
open Matrix MeasureTheory Filter
open scoped Matrix.Norms.L2Operator Topology ComplexOrder
attribute [local instance] YM.CF.opCStarAlgebra
noncomputable section
variable {N : ℕ+}

/-- Integrate the gauge weight while fixing all transports and all
plaquettes that can appear in the sources. -/
def marginal (w : GaugeField (N*2) → ℝ) (V : Data N) :=
  ∫ U, w (fill V U) ∂gaugeMeasure (N*2)

/-- Only the gauge weight is integrated in the inner integral. -/
theorem weighted_integral (w : GaugeField (N*2) → ℝ) (A : GaugeField (N*2) → ℂ)
    (a : ∀ U W, read U = read W → A U = A W)
    (h : Integrable (fun U => (w U : ℂ) * A U) (gaugeMeasure (N*2))) :
    (∫ U, (w U : ℂ) * A U ∂gaugeMeasure (N*2)) =
    ∫ V, (marginal w V : ℂ) * A (fill V (trivialField (N*2))) ∂prior N := by
  rw [disintegrate h]
  apply integral_congr_ae
  refine ae_of_all _ fun V => ?_
  dsimp only [marginal]
  rw [← integral_complex_ofReal,← integral_mul_const]
  refine integral_congr_ae (ae_of_all _ fun U => ?_)
  dsimp only
  rw [a (fill V U) (fill V (trivialField (N*2))) (by rw [read_fill,read_fill])]

theorem marginal_measurable {w : GaugeField (N*2) → ℝ} (m : Measurable w) :
    Measurable (marginal w) := by
  exact ((m.comp fill_continuous.measurable).stronglyMeasurable.integral_prod_right'
    (ν:=gaugeMeasure (N*2))).measurable

theorem marginal_nonneg {w : GaugeField (N*2) → ℝ} (h : ∀ U, 0 ≤ w U) (V : Data N) :
    0 ≤ marginal w V := integral_nonneg fun _ => h _

theorem fill_integrable {w : GaugeField (N*2) → ℝ} (h : Continuous w) (V : Data N) :
    Integrable (fun U => w (fill V U)) (gaugeMeasure (N*2)) :=
  (h.comp (fill_continuous.comp (continuous_const.prodMk continuous_id))).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- Change the gauge density after fixing just the ten readings per site.
At a zero of the denominator the marginal of the new weight will also
vanish under the domination hypothesis proved below. -/
def ratio (w v : GaugeField (N*2) → ℝ) (V : Data N) :=
  marginal v V / marginal w V

variable {w v : GaugeField (N*2) → ℝ}

theorem marginal_domination (s : Continuous w) (m : Measurable v)
    (n : ∀ U, 0 ≤ v U) {C : ℝ} (b : ∀ U, v U ≤ C * w U) (V : Data N) :
    marginal v V ≤ C * marginal w V := by
  have z := (fill_integrable s V).const_mul C
  have p : Measurable (fun U : GaugeField (N*2) => v (fill V U)) :=
    m.comp (fill_continuous.comp (continuous_const.prodMk continuous_id)).measurable
  apply le_trans _ (le_of_eq (integral_const_mul C (fun U => w (fill V U))))
  refine integral_mono (z.mono' p.aestronglyMeasurable ?_) z (fun U => b _)
  refine ae_of_all _ fun U => ?_
  rw [Real.norm_of_nonneg (n _)]
  exact b _

theorem ratio_measurable (s : Measurable w) (m : Measurable v) : Measurable (ratio w v) :=
  (marginal_measurable m).div (marginal_measurable s)

/-- A statement on every fibre. The only division here concerns the
gauge marginal. The gluino vacuum does not enter it. -/
theorem ratio_bounds (s : Continuous w) (h : ∀ U, 0 ≤ w U) (m : Measurable v)
    (n : ∀ U, 0 ≤ v U) {C : ℝ} (p : 0 ≤ C) (b : ∀ U, v U ≤ C * w U) (V : Data N) :
    0 ≤ ratio w v V ∧ ratio w v V ≤ C ∧
    marginal w V * ratio w v V = marginal v V := by
  have z := marginal_domination s m n b V
  have a := marginal_nonneg n V
  have f := marginal_nonneg h V
  refine ⟨div_nonneg a f,?_⟩
  unfold ratio
  rcases f.eq_or_lt with e|e
  · have j : marginal v V = 0 := le_antisymm (z.trans (by rw [← e,mul_zero])) a
    simp [j,p]
  exact ⟨(div_le_iff₀ e).mpr z,mul_div_cancel₀ _ e.ne'⟩

theorem compress {w v : GaugeField (N*2) → ℝ}
    (s : Continuous w) (h : ∀ U, 0 ≤ w U) (m : Measurable v)
    (n : ∀ U, 0 ≤ v U) {C : ℝ} (p : 0 ≤ C) (b : ∀ U, v U ≤ C * w U)
    (A : GaugeField (N*2) → ℂ) (a : ∀ U W, read U = read W → A U = A W)
    (z : Integrable (fun U => (w U : ℂ) * A U) (gaugeMeasure (N*2)))
    (u : Integrable (fun U => (v U : ℂ) * A U) (gaugeMeasure (N*2))) :
    (∫ U, (w U : ℂ) * ((ratio w v (read U) : ℂ) * A U) ∂gaugeMeasure (N*2)) =
    ∫ U, (v U : ℂ) * A U ∂gaugeMeasure (N*2) := by
  have q := ratio_bounds s h m n p b
  let R := fun U => (ratio w v (read U) : ℂ)
  have r : Measurable R :=
    Complex.continuous_ofReal.measurable.comp ((ratio_measurable s.measurable m).comp read_continuous.measurable)
  have B : ∀ U, ‖R U‖ ≤ C := fun U => by
    rw [show R U = (ratio w v (read U) : ℂ) by rfl,Complex.norm_of_nonneg (q (read U)).1]
    exact (q _).2.1
  have f := z.bdd_mul r.aestronglyMeasurable (ae_of_all _ B)
  have k : Integrable (fun U => (w U : ℂ) * (R U * A U)) (gaugeMeasure (N*2)) := by
    simp_rw [mul_left_comm (R _) (↑(w _) : ℂ)] at f
    exact f
  have e : ∀ U W, read U = read W → R U * A U = R W * A W := by
    intro U W l
    unfold R
    rw [l,a U W l]
  rw [weighted_integral w _ e k,weighted_integral v A a u]
  refine integral_congr_ae (ae_of_all _ fun V => ?_)
  dsimp only [R]
  rw [read_fill,← mul_assoc,← Complex.ofReal_mul,(q V).2.2]

open Occupied

/-- Pointwise domination at fixed volume. The constant may grow with N. -/
theorem mask_domination {c : SU2 → ℝ} (hc : IsCutoff c) (β : ℝ)
    {t : ℝ} (F : GaugeField (N*2) → ℝ) (f : Continuous F)
    (s : ∀ U ∈ hardSet (N*2) t, 0 < wilsonWeight β c U) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ U, (hardSet _ t).indicator (fun V => Real.exp (-F V)) U ≤
      C * wilsonWeight β c U := by
  have v : ContinuousOn (fun U => Real.exp (-F U) / wilsonWeight β c U) (hardSet _ t) :=
    f.neg.rexp.continuousOn.div ((wilsonFamily N β hc).continuous.continuousOn)
      (fun U h => (s U h).ne')
  obtain ⟨C,hC⟩ := (hard_closed _ t).isCompact.exists_bound_of_continuousOn v
  refine ⟨max C 0,le_max_right _ _,fun U => ?_⟩
  by_cases k : U ∈ hardSet (N*2) t
  · rw [Set.indicator_of_mem k]
    exact (div_le_iff₀ (s U k)).mp ((le_abs_self _).trans ((hC U k).trans (le_max_left _ _)))
  rw [Set.indicator_of_notMem k]
  exact mul_nonneg (le_max_right _ _) (Wilson.nonnegative hc.nonneg _ _)

/-- The projected ratio of gauge weights. -/
def projected (β : ℝ) (c : SU2 → ℝ) (t : ℝ) (F : GaugeField (N*2) → ℝ) (V : Data N) :=
  ratio (wilsonWeight β c) ((hardSet _ t).indicator (fun U => Real.exp (-F U))) V

theorem projected_bounded {c : SU2 → ℝ} (hc : IsCutoff c) (β : ℝ)
    {t : ℝ} (p : 0 < t) (F : GaugeField (N*2) → ℝ) (f : Continuous F)
    (s : ∀ U ∈ hardSet (N*2) t, 0 < wilsonWeight β c U) :
    Measurable (projected β c t F) ∧
    ∃ C : ℝ, ∀ V, 0 ≤ projected β c t F V ∧ projected β c t F V ≤ C := by
  obtain ⟨m,_,n,_⟩ := hard_data _ (hard_closed _ t) (hard_neighborhood _ p) F f
  obtain ⟨C,h,b⟩ := mask_domination hc β F f s
  have w : Continuous (wilsonWeight (N:=N*2) β c) := (wilsonFamily N β hc).continuous
  have z := ratio_bounds w (Wilson.nonnegative hc.nonneg _) m n h b
  exact ⟨ratio_measurable w.measurable m,C,fun V => ⟨(z V).1,(z V).2.1⟩⟩

/-- Direct equality for each source, including the vacuum. No bounds on
conditional fermion quotients or strict positivity of local masses occur. -/
theorem projected_word {c : SU2 → ℝ} (hc : IsCutoff c) (β : ℝ)
    {t : ℝ} (p : 0 < t) (F : GaugeField (N*2) → ℝ) (f : Continuous F)
    (s : ∀ U ∈ hardSet (N*2) t, 0 < wilsonWeight β c U)
    {O : GaugeField (N*2) → Grassmann N} (o : Tame O)
    (e : ∀ U W, read U = read W → O U = O W) :
    Tame (fun U => (projected β c t F (read U) : ℂ) • O U) ∧
    expectation β c (fun U => (projected β c t F (read U) : ℂ) • O U) =
      expectation β c (fun U => (relative β c t F U : ℂ) • O U) := by
  obtain ⟨q,D,a⟩ := projected_bounded hc β p F f s
  refine ⟨o.smul (Complex.continuous_ofReal.measurable.comp (q.comp read_continuous.measurable))
    ⟨D,fun U => ?_⟩,?_⟩
  · dsimp only [Function.comp_apply]
    rw [Complex.norm_of_nonneg (a _).1]
    exact (a _).2
  obtain ⟨m,b,n,_,j⟩ := hard_data _ (hard_closed _ t) (hard_neighborhood _ p) F f
  obtain ⟨C,h,d⟩ := mask_domination hc β F f s
  have w : Continuous (wilsonWeight (N:=N*2) β c) := (wilsonFamily N β hc).continuous
  let A := fun U => berezin (gaussian (onSpin chargeConj * overlap (opposite N) (fermionLinks U)) * O U)
  have g : ∀ U W, read U = read W → A U = A W := by
    intro U W k
    unfold A
    rw [same_links k,e _ _ k]
  have u := masked_integrable _ m b (fun U r =>
    (wilsonFamily N β hc).regular U (s U ((j U).mp r)).ne') o
  have z := compress w (Wilson.nonnegative hc.nonneg _) m n h d A g
    (integrand_integrable (opposite N) (wilsonFamily N β hc) o) u
  rw [expectation,expectation,relative_integral β F s]
  apply congrArg (· / _)
  simp only [latticeIntegral,mul_smul_comm,map_smul,smul_eq_mul]
  exact z

theorem projected_vacuum {c : SU2 → ℝ} (hc : IsCutoff c) (β : ℝ)
    {t : ℝ} (p : 0 < t) (F : GaugeField (N*2) → ℝ) (f : Continuous F)
    (s : ∀ U ∈ hardSet (N*2) t, 0 < wilsonWeight β c U) :
    0 < expectation β c (fun U => (projected β c t F (read U) : ℂ) • (1 : Grassmann N)) := by
  rw [(projected_word hc β p F f s (tame_const (1 : Grassmann N)) (fun _ _ _ => rfl)).2]
  exact relative_positive hc β p F f s

/-- A single scalar function of the ten readings works for all orders,
all labels, all sites and all mixing matrices, including the empty word. -/
theorem all_fields {c : SU2 → ℝ} (hc : IsCutoff c) (β : ℝ)
    {t : ℝ} (p : 0 < t) (F : GaugeField (N*2) → ℝ) (f : Continuous F)
    (s : ∀ U ∈ hardSet (N*2) t, 0 < wilsonWeight β c U)
    (Z : Matrix Field Field ℂ) {k : ℕ} (l : Fin k → Field) (y : Fin k → Lattice N) :
    let O := fun U => (List.ofFn fun j => ∑ m, Z (l j) m • latticeField (y j) U m).prod
    let v := (hardSet _ t).indicator (fun U => Real.exp (-F U))
    let D := expectation β c (fun U => (projected β c t F (read U) : ℂ) • (1 : Grassmann N))
    0 < D ∧
    expectation β c (fun U => (projected β c t F (read U) : ℂ) • O U) / D =
      (∫ U, (v U : ℂ) * berezin (gaussian (onSpin chargeConj *
        overlap (opposite N) (fermionLinks U)) * O U) ∂gaugeMeasure (N*2)) /
      (∫ U, (v U : ℂ) * berezin (gaussian (onSpin chargeConj *
        overlap (opposite N) (fermionLinks U))) ∂gaugeMeasure (N*2)) := by
  intro O v D
  have e : ∀ U W, read U = read W → O U = O W := by
    intro U W z
    simp only [O,same_field z]
  refine ⟨projected_vacuum hc β p F f s,?_⟩
  unfold D
  rw [(projected_word hc β p F f s (fields_smooth Z l y).tame e).2,
    (projected_word hc β p F f s (tame_const (1 : Grassmann N)) (fun _ _ _ => rfl)).2]
  exact relative_quotient hc β F s O

end
end Paper.Readings
