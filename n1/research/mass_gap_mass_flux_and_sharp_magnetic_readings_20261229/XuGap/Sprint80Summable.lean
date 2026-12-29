import XuGap.Sprint80Intervals

/-! # A deterministic summable choice before the displacement is chosen -/

noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal
namespace XuGap.Sprint80

/-- The same indices work for the integral and pointwise series. -/
theorem ae_sum {μ : Measure ℝ} (f : ℕ → ℝ → ℝ)
    (hf : ∀ n, Integrable (f n) μ)
    (hs : Summable fun n => ∫ x, |f n x| ∂μ) :
    ∀ᵐ x ∂μ, Summable fun n => |f n x| := by
  have hm (n : ℕ) : AEMeasurable (fun x => ‖f n x‖ₑ) μ := (hf n).1.enorm
  have hfin : (∫⁻ x, ∑' n, ‖f n x‖ₑ ∂μ) ≠ ∞ := by
    rw [lintegral_tsum hm]
    simp_rw [← ofReal_integral_norm_eq_lintegral_enorm (hf _), Real.norm_eq_abs]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => integral_nonneg fun _ => abs_nonneg _) hs]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_lt_top' (AEMeasurable.ennreal_tsum hm) hfin] with x hx
  simp_rw [← Real.norm_eq_abs]
  exact (ENNReal.tsum_coe_ne_top_iff_summable_coe (f := fun n => ‖f n x‖₊)).mp hx.ne

namespace Boxes
variable (B : Boxes)

/-- These explicit bounds concern different intervals. -/
structure Budget (s : ℕ → ℕ) : Prop where
  mono : StrictMono s
  fullError : ∀ n, B.E (s n) < (1/2 : ℝ)^n
  logError : ∀ n, B.U (s n) < (1/2 : ℝ)^n
  energyError : ∀ n, B.cost (s n) < (1/2 : ℝ)^n

namespace Source
variable {B} (h : B.Source)
include h

theorem budget : ∃ s, B.Budget s := by
  have H (n : ℕ) : ∀ᶠ i in atTop,
      B.E i < (1/2 : ℝ)^n ∧ B.U i < (1/2 : ℝ)^n ∧ B.cost i < (1/2 : ℝ)^n := by
    have ht := eventually_lt_nhds (show (0 : ℝ) < (1/2 : ℝ)^n by positivity)
    exact (h.neg_zero.eventually ht).and ((h.zeroU.eventually ht).and (h.cost_zero.eventually ht))
  obtain ⟨s, hs, he⟩ := extraction_forall_of_eventually H
  exact ⟨s, hs, fun n => (he n).1, fun n => (he n).2.1, fun n => (he n).2.2⟩

theorem integralSeries {s : ℕ → ℕ} (hs : B.Budget s) (l : ℕ → ℕ) :
    Summable fun n => ∫ x, |B.e (s n) (l n) x| ∂B.inner :=
  Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => abs_nonneg _)
    (fun n => (h.abs_le_cost (s n) (l n)).trans (hs.energyError n).le) summable_geometric_two

theorem fullSeries {s : ℕ → ℕ} (hs : B.Budget s) (l : ℕ → ℕ) :
    Summable fun n => ∫ x, B.negE (s n) (l n) x ∂B.full :=
  Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => le_max_right _ _)
    (fun n => (h.neg_le (s n) (l n)).trans (hs.fullError n).le) summable_geometric_two

theorem pointSeries {s : ℕ → ℕ} (hs : B.Budget s) :
    ∀ᵐ x ∂B.inner, ∀ l, Summable fun n => |B.e (s n) l x| := by
  refine ae_all_iff.mpr fun l => ae_sum (fun n => B.e (s n) l)
    (fun n => (h.energy _ _).mono_measure B.inner_le) (h.integralSeries hs (fun _ => l))

/-- Fatou on precisely the same deterministic indices, with no further
exceptional set required for varying candidate refinements. -/
theorem deficit (s : ℕ → ℕ) : ∀ᵐ x ∂B.inner,
    ∃ b : ℕ, ∃ t : ℕ → ℕ, StrictMono t ∧ ∀ n, B.H (s (t n)) 0 x < b := by
  have hexp (i : ℕ) :
      (∫⁻ x, ENNReal.ofReal (Real.exp (B.θ * B.H i 0 x)) ∂B.full) ≤ ENNReal.ofReal B.D := by
    rw [← ofReal_integral_eq_lintegral_ofReal (h.expInt i 0)
      (Eventually.of_forall fun _ => Real.exp_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (h.expBound i 0)
  have hi := NativeSchwartz.originalU05Deficit_integrable851 B.full (fun i => B.H i 0)
    B.θ B.hθ (fun i => h.measH i 0) hexp
  have ha := NativeSchwartz.originalU05Deficit_subsequence851 B.full
    (fun i x => ENNReal.ofReal (B.H i 0 x))
    (fun i => ENNReal.measurable_ofReal.comp (h.measH i 0))
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) hi s
  filter_upwards [ae_mono B.inner_le ha] with x hx
  obtain ⟨b,t,ht,hb⟩ := hx
  refine ⟨b,t,ht,fun n => lt_of_not_ge fun hn => ?_⟩
  have hle := ENNReal.ofReal_le_ofReal hn
  rw [ENNReal.ofReal_natCast] at hle
  exact (not_lt_of_ge hle) (hb n)

end Source
end Boxes
end XuGap.Sprint80

#print axioms XuGap.Sprint80.ae_sum
#print axioms XuGap.Sprint80.Boxes.Source.budget
#print axioms XuGap.Sprint80.Boxes.Source.integralSeries
#print axioms XuGap.Sprint80.Boxes.Source.fullSeries
#print axioms XuGap.Sprint80.Boxes.Source.pointSeries
#print axioms XuGap.Sprint80.Boxes.Source.deficit
