import ExactContacts.DropIntegral

/-!
# Nonnegative estimates with a summable integrated bound vanish almost everywhere
-/

noncomputable section
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
open MeasureTheory Filter Topology
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open LatticeGap LatticeGap.Xi ExactContacts.Marked ExactContacts.Radial
namespace ExactContacts.Curvature

variable {n : ℕ} [NeZero n] {β t c C : ℝ}

attribute [local instance] linkProb
namespace TiltLaw

variable {P : Bool} (l : TiltLaw n P) {x y h : ℝ}

variable {μ : Measure ℝ} [IsFiniteMeasure μ]

theorem exceptional {S : ℕ → Set ℝ} {u : ℕ → ℝ}
    (s : Summable u) (b : ∀ᶠ N in atTop, μ.real (S N) ≤ u N) :
    ∀ᵐ x ∂μ, ∀ᶠ N in atTop, x ∉ S N := by
  have p N : 0 ≤ μ.real (S N) := measureReal_nonneg
  have h : Summable fun N => μ.real (S N) := by
    refine Summable.of_norm_bounded_eventually u s ?_
    rw [Nat.cofinite_eq_atTop]
    simpa only [Real.norm_eq_abs,abs_of_nonneg (p _)] using b
  apply ae_eventually_not_mem
  have g := ENNReal.ofReal_tsum_of_nonneg p h
  simp only [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)] at g
  rw [←g]
  exact ENNReal.ofReal_ne_top

theorem vanishing {f : ℕ → ℝ → ℝ} {u : ℕ → ℝ}
    (s : Summable u) (b : ∀ᶠ N in atTop,
      (0 ≤ᶠ[ae μ] f N) ∧ Integrable (f N) μ ∧ (∫ x, f N x ∂μ) ≤ u N) :
    ∀ᵐ x ∂μ, Tendsto (fun N => f N x) atTop (𝓝 0) := by
  have p : ∀ᵐ x ∂μ, ∀ᶠ N in atTop, 0 ≤ f N x := by
    obtain ⟨N,y⟩ := eventually_atTop.mp b
    have t : ∀ᵐ x ∂μ, ∀ j : ℕ, N ≤ j → 0 ≤ f j x := by
      refine ae_all_iff.mpr fun j => ?_
      by_cases z : N ≤ j
      · exact (y j z).1.mono fun x a _ => a
      exact .of_forall fun _ a => (z a).elim
    exact t.mono fun _ a => eventually_atTop.mpr ⟨N,a⟩
  have e : ∀ᵐ x ∂μ, ∀ j : ℕ, ∀ᶠ N in atTop, f N x < 1/(j+1:ℝ) := by
    refine ae_all_iff.mpr fun j => ?_
    let a := 1/(j+1:ℝ)
    have ha : 0 < a := by unfold a; positivity
    have h : ∀ᶠ N in atTop, μ.real {x | a ≤ f N x} ≤ a⁻¹*u N := by
      filter_upwards [b] with N v
      rw [←div_eq_inv_mul,le_div_iff₀' ha]
      exact (mul_meas_ge_le_integral_of_nonneg v.1 v.2.1 a).trans v.2.2
    exact (exceptional (s.mul_left _) h).mono fun _ t => t.mono fun _ v => lt_of_not_ge v
  filter_upwards [p,e] with x h g
  refine Metric.tendsto_nhds.mpr fun ε u => ?_
  obtain ⟨j,v⟩ := (tendsto_one_div_add_atTop_nhds_zero_nat.eventually
    (gt_mem_nhds u)).exists
  filter_upwards [h,g j] with N w t
  rw [Real.dist_eq,sub_zero,abs_of_nonneg w]
  exact t.trans v

end TiltLaw

end ExactContacts.Curvature
