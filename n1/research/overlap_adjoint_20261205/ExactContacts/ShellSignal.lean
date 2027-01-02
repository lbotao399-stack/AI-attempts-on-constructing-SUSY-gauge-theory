import ExactContacts.RunningShell

/-!
# The selected magnetic signal and every separated upper test inside one action window
-/

noncomputable section
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
open MeasureTheory Filter Topology
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open LatticeGap LatticeGap.Xi ExactContacts.Marked ExactContacts.Radial
namespace ExactContacts.Curvature

variable {n : ℕ} [NeZero n] {β t c C : ℝ}

open XuGap.MagneticGrid MagneticVacuum
variable {L : ℝ} {P : Programme}

theorem window_comparison (v : vacuum_test (1/2) 2 L) (h : pair_test (1/2) 2 L)
    (X : Auxiliary P) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ i in atTop, ∀ᶠ N in atTop,
      Marked.Comparison X (rejected X L) r i N := by
  obtain ⟨r,l,C,c,z⟩ := spread_tails (by norm_num : (0:ℝ)<1/2) h X
  obtain ⟨M,w⟩ := v
  have e := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)).comp (volume_tends X)
  refine ⟨r,l,?_⟩
  filter_upwards [z] with i y
  filter_upwards [running_ceiling X i,(running P.tr i).eventually_ge_atTop 1,
    (size_tends X).eventually_ge_atTop M,
    (e.mul_const C).eventually_le_const (by simp : (0:ℝ)*C < 1/2),y] with N k g j b f
  let β := P.tr.β i N
  let S := rejected X L i N
  have m := original_pos X i N
  have a : MeasurableSet S := outside_meas _ _ _ _
  have u : 0 ≤ removed true (X.size N) β L := integral_nonneg (bare_nonneg _ _)
  have d : (∫ U in S, twistedGauge β U * emptyRead U ∂linkMeasure (X.size N)) ≤
      1/2 * (Magnetic.vacuum (X.size N) β 0).re := by
    have t := ignored_weight (X.lattice N) true β L
    have l₀ : weight (n:=X.size N) true β = fun U => twistedGauge β U * emptyRead U :=
      funext (probe_zero (X.lattice N) β)
    rw [l₀] at t
    exact t.trans ((le_mul_of_one_le_left u (one_le_pow₀ (by norm_num))).trans
      ((w _ j β g k true true).trans (mul_le_mul_of_nonneg_right
        (pow_le_of_le_one (by norm_num) (by norm_num) (pow_ne_zero 4 (NeZero.ne (X.size N)))) m.le)))
  have m₀ := integral_add_compl a (vacuum_integrable (P.tr.β_nonneg i N))
  rw [←vacuum_on_links (X.lattice N).even] at m₀
  have o : 0 ≤ ∫ U in S, twistedGauge β U * emptyRead U ∂linkMeasure (X.size N) :=
    integral_nonneg fun U => mul_nonneg (gauge_positive _ _) (empty_bound _).1
  refine ⟨(le_add_of_nonneg_left o).trans_eq m₀,?_,fun R => ⟨?_,?_⟩⟩
  · unfold remaining
    linarith! only [m₀,d]
  · exact setIntegral_le_integral (spread_integrable (X.lattice N) _ _)
      (.of_forall (spread_nonneg (X.lattice N) _ _))
  refine (spread_mono (X.lattice N) _ (min_le_right r R)).trans ?_
  have x := f (min r R)
  rw [←mul_assoc] at x
  have u₀ := integral_add_compl a (spread_integrable (X.lattice N) β (min r R))
  have p : 0 ≤ spread (X.size N) β r := integral_nonneg (spread_nonneg (X.lattice N) _ _)
  have e₀ := x.trans ((mul_le_mul_of_nonneg_right b p).trans
    (mul_le_mul_of_nonneg_left (spread_mono (X.lattice N) _ (min_le_left r R)) (by norm_num)))
  unfold Marked.retained
  unfold Marked.spread at e₀ ⊢
  linarith! only [e₀,u₀]

theorem shell_signal :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ {P : Programme} (X : Auxiliary P), Preserved X (rejected X L) := by
  obtain ⟨L,l,a,b⟩ := common_shell (by norm_num : (0:ℝ) < 1/2) (by norm_num : (0:ℝ) < 2)
  refine ⟨L,l,?_⟩
  intro P X
  obtain ⟨r,p,y⟩ := window_comparison a b X
  refine ⟨?_,signal_retained X _ p y,pairs_retained X _ p y⟩
  filter_upwards [y] with i z
  filter_upwards [z] with N e
  linarith only [e.2.1,original_pos X i N]

end ExactContacts.Curvature
