import ChargeLimit.CurrentWindow

/-! All integrals in the splitting identity are over the actual
spatial slice at a strictly positive time. -/
noncomputable section
open Filter Set MeasureTheory
open scoped Topology
namespace ChargeLimit.VacuumSign
variable {s t h L M : ℝ} {n m : ℕ} {f g : ℝ → ℝ}
variable {N : ℕ} {R B C D J : ℝ}
variable {χ ζ : Profile} {j : Current} {H : ℝ → ℝ}

lemma away_test (a : Local ζ) (w : Window χ B) (hR : 0 < R) :
    Continuous (away ζ χ R) ∧ HasCompactSupport (away ζ χ R) :=
  ⟨(continuous_const.sub a.cont).mul (w.scaled hR).1,
    HasCompactSupport.mul_left (f:=fun z => 1-ζ z) (w.scaled hR).2⟩

lemma test_integrable (h : Continuous ζ ∧ HasCompactSupport ζ) (hj : Continuous (j t)) :
    Integrable (fun z => ζ z * j t z) :=
  (h.1.mul hj).integrable_of_hasCompactSupport (h.2.mul_right (f':=j t))

theorem cut (a : Local ζ) (w : Window χ B) (hR : 0 < R) (hj : Continuous (j t)) :
    panel χ j R t - read ζ j t - read (away ζ χ R) j t =
      ∫ z, ζ z * (scale χ R z - 1) * j t z := by
  have hx := test_integrable (w.scaled hR) hj
  have hy := test_integrable (ζ:=ζ) ⟨a.cont,a.compact⟩ hj
  have hz := test_integrable (away_test a w hR) hj
  unfold panel read
  rw [← integral_sub hx hy,← integral_sub (hx.sub' hy) hz]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only [away]
  ring

lemma slice_bound (hχ : Continuous χ ∧ HasCompactSupport χ)
    (hb : ∀ z, |j t z| ≤ C) : |read χ j t| ≤ C * mass χ := by
  have hi := (hχ.1.integrable_of_hasCompactSupport hχ.2 (μ:=volume)).abs
  rw [read,mass,← integral_const_mul,← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (hi.const_mul C) (Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs,abs_mul,mul_comm]
  exact mul_le_mul_of_nonneg_right (hb z) (abs_nonneg _)

lemma panel_tail (w : Window χ B) (hR : 0 < R)
    (hb : ∀ t, 1 ≤ t → ∀ z, |j t z| ≤ C) : Tail (panel χ j R) :=
  ⟨C * mass (scale χ R),fun t ht => (le_abs_self _).trans
    (slice_bound (w.scaled hR) (hb t ht))⟩

end ChargeLimit.VacuumSign
