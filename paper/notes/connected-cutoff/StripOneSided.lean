import StripFieldUniform

/-! # Only the unfavorable part of the positive-mass response is needed

At each time and site the response may have an arbitrary negative real
part. The offset below is selected continuously from the actual response,
so the site hypothesis requires no measurable selection.
-/
namespace Paper.Reflection
open Occupied MeasureTheory
open scoped ComplexOrder
noncomputable section

def stripOffset (z : ℂ) : ℂ := (max (-z.re) 0 : ℝ)

theorem stripOffset_nonneg (z : ℂ) : 0 ≤ stripOffset z :=
  Complex.zero_le_real.mpr (le_max_right _ _)

theorem stripOffset_best {z u : ℂ} (h : 0 ≤ u) :
    ‖z + stripOffset z‖ ≤ ‖z + u‖ := by
  obtain ⟨hr,hi⟩ := Complex.le_def.mp h
  simp only [Complex.zero_re,Complex.zero_im] at hr hi
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),← Complex.normSq_eq_norm_sq,
    ← Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.normSq_apply]
  simp only [stripOffset,Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,← hi]
  apply add_le_add_left
  rcases le_total 0 z.re with hp|hp
  · rw [max_eq_right (neg_nonpos.mpr hp),add_zero]
    exact mul_self_le_mul_self hp (le_add_of_nonneg_right hr)
  · rw [max_eq_left (neg_nonneg.mpr hp),add_neg_cancel,zero_mul]
    exact mul_self_nonneg _

variable {N : ℕ+} (β : ℝ) {w : SU2 → ℝ} (hw : IsCutoff w)
    (O : GaugeField (N*2) → Grassmann N) (ht : Tame O)
    {m : ℝ} (hm : 0 < m) (hm1 : m ≤ 1)

include ht hm hm1

theorem stripMassResponse_continuous (x : Lattice N) :
    Continuous (stripMassResponse β hw O m x) := by
  have h := weightLaw_regular (wilsonFamily N β hw)
  have h0 := weightLaw_vacuum (wilsonFamily N β hw) (opposite N)
  refine tiltConnected_continuous stripEnergy_continuous (amplitude_integrable (opposite N) h ht)
    (gluino_mass_integrable (opposite N) h m) ?_ (stripSite_continuous x)
  intro t
  have hr := (stripPath_ae _ t _).mpr h
  rw [← stripPath_integral,← mass_partition_value (opposite N) hr hm.le hm1]
  exact Complex.ofReal_ne_zero.mpr (stripPath_positive _ h
    (original_mass_pos (opposite N) h h0 hm hm1) t).ne'

theorem stripMassResponse_one_sided {B : ℝ}
    (hb : ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ x ∈ stripSites N,
      ∃ u : ℂ, 0 ≤ u ∧ ‖stripMassResponse β hw O m x t + u‖ ≤ B) :
    ∃ u : ℂ, 0 ≤ u ∧ ‖stripMassResidual β hw O m + u‖ ≤ (stripSites N).card * B := by
  let f := stripMassResponse β hw O m
  let F := fun t => ∑ x ∈ stripSites N, f x t
  let G := fun t => ∑ x ∈ stripSites N, stripOffset (f x t)
  have hf (x) : Continuous (f x) := stripMassResponse_continuous β hw O ht hm hm1 x
  have hF : Continuous F := continuous_finsetSum _ fun x _ => hf x
  have hG : Continuous G := continuous_finsetSum _ fun x _ =>
    Complex.continuous_ofReal.comp (((Complex.continuous_re.comp (hf x)).neg).max continuous_const)
  have hp : 0 ≤ ∫ t in (0:ℝ)..1, G t := by
    rw [intervalIntegral.integral_of_le zero_le_one]
    exact integral_nonneg fun t => Finset.sum_nonneg fun x _ => stripOffset_nonneg _
  refine ⟨_,hp,?_⟩
  rw [stripMassResponse_integral β hw O ht hm hm1,
    ← intervalIntegral.integral_add (hF.intervalIntegrable _ _) (hG.intervalIntegrable _ _)]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const
    (C:=(stripSites N).card * B) ?_).trans_eq (by norm_num)
  intro t ht'
  have hti : t ∈ Set.Icc (0:ℝ) 1 := by
    rw [Set.uIoc_of_le zero_le_one] at ht'
    exact Set.Ioc_subset_Icc_self ht'
  change ‖F t + G t‖ ≤ _
  unfold F G
  rw [← Finset.sum_add_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _x ∈ stripSites N, B := by
      refine Finset.sum_le_sum fun x hx => ?_
      obtain ⟨u,hu,he⟩ := hb t hti x hx
      exact (stripOffset_best hu).trans he
    _ = _ := by rw [Finset.sum_const,nsmul_eq_mul]

end
end Paper.Reflection
