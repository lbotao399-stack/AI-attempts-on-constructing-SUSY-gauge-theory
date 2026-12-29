import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! Uniform integrable square-root singularity for the real parts
of all original analytic zero factors. -/
noncomputable section
open MeasureTheory Set Filter Topology
namespace XuGap.NativeSchwartz

def originalU05PositiveSingular851 (t:ℝ):ℝ :=
  (Ioo (0:ℝ) 1).indicator (fun t=>t^(-(1:ℝ)/2)) t
def originalU05TwoSidedSingular851 (t:ℝ):ℝ :=
  originalU05PositiveSingular851 t+originalU05PositiveSingular851 (-t)

theorem originalU05PositiveSingular_integrable851:
    Integrable originalU05PositiveSingular851 volume:=by
  unfold originalU05PositiveSingular851
  rw [integrable_indicator_iff measurableSet_Ioo]
  exact (intervalIntegral.integrableOn_Ioo_rpow_iff (t:=1) (by norm_num)).2 (by norm_num)

theorem originalU05TwoSidedSingular_integrable851:
    Integrable originalU05TwoSidedSingular851 volume:=by
  have h:=originalU05PositiveSingular_integrable851
  have hn:Integrable (fun t:ℝ=>originalU05PositiveSingular851 (-t)) volume:=
    ((Measure.measurePreserving_neg (volume:Measure ℝ)).integrable_comp
      h.aestronglyMeasurable).2 h
  exact h.add hn

theorem originalU05TwoSidedSingular_nonneg851 (t:ℝ):0≤originalU05TwoSidedSingular851 t:=by
  unfold originalU05TwoSidedSingular851 originalU05PositiveSingular851
  apply add_nonneg <;> apply indicator_nonneg
  · intro x hx;exact Real.rpow_nonneg hx.1.le _
  · intro x hx;exact Real.rpow_nonneg hx.1.le _

theorem originalU05Singular_dominated851 (t:ℝ):
    |t|^(-(1:ℝ)/2)≤1+originalU05TwoSidedSingular851 t:=by
  by_cases ht:t=0
  · subst t
    norm_num [Real.zero_rpow (by norm_num:-(1:ℝ)/2≠0),originalU05TwoSidedSingular851,originalU05PositiveSingular851]
  by_cases h:|t|<1
  · by_cases hp:0<t
    · have ht':t<1:=by simpa [abs_of_pos hp] using h
      have hpos:t∈Ioo (0:ℝ) 1:=⟨hp,ht'⟩
      have hneg:-t∉Ioo (0:ℝ) 1:=by intro hn;linarith [hn.1]
      simp [originalU05TwoSidedSingular851,originalU05PositiveSingular851,hpos,hneg,abs_of_pos hp]
    · have hn:t<0:=lt_of_le_of_ne (le_of_not_gt hp) ht
      have ht':-t<1:=by simpa [abs_of_neg hn] using h
      have hpos:-t∈Ioo (0:ℝ) 1:=⟨neg_pos.mpr hn,ht'⟩
      have hneg:t∉Ioo (0:ℝ) 1:=by intro hn';linarith [hn'.1]
      simp [originalU05TwoSidedSingular851,originalU05PositiveSingular851,hpos,hneg,abs_of_neg hn]
  · have h1:1≤|t|:=le_of_not_gt h
    have hr:|t|^(-(1:ℝ)/2)≤1:=Real.rpow_le_one_of_one_le_of_nonpos h1 (by norm_num)
    exact hr.trans (le_add_of_nonneg_right (originalU05TwoSidedSingular_nonneg851 t))

theorem originalU05ShiftedSingular_bound851 (a:ℝ):
    IntegrableOn (fun t:ℝ=>|t-a|^(-(1:ℝ)/2)) (Icc 0 1) volume ∧
      (∫ t in Icc (0:ℝ) 1,|t-a|^(-(1:ℝ)/2))≤
        1+∫ t:ℝ,originalU05TwoSidedSingular851 t:=by
  let g:=fun t:ℝ=>originalU05TwoSidedSingular851 (t-a)
  have hf:=originalU05TwoSidedSingular_integrable851
  have hg:Integrable g volume:=by
    change Integrable (fun t:ℝ=>originalU05TwoSidedSingular851 (t+(-a))) volume
    exact ((measurePreserving_add_right (volume:Measure ℝ) (-a)).integrable_comp
      hf.aestronglyMeasurable).2 hf
  have h1:IntegrableOn (fun _:ℝ=>(1:ℝ)) (Icc 0 1) volume:=integrableOn_const.2
    (.inr (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top))
  have hdom:∀ᵐ t ∂volume.restrict (Icc (0:ℝ) 1),
    ‖|t-a|^(-(1:ℝ)/2)‖≤1+g t:=Eventually.of_forall fun t=>by
      rw [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
      exact originalU05Singular_dominated851 _
  have hmeas:Measurable (fun t:ℝ=>|t-a|^(-(1:ℝ)/2)):=by fun_prop
  have hi:IntegrableOn (fun t:ℝ=>|t-a|^(-(1:ℝ)/2)) (Icc 0 1) volume:=
    (h1.add hg.integrableOn).mono' hmeas.aestronglyMeasurable hdom
  refine ⟨hi,?_⟩
  have hb:=integral_mono_ae hi (h1.add hg.integrableOn) (Eventually.of_forall fun t=>originalU05Singular_dominated851 (t-a))
  change (∫ t in Icc (0:ℝ) 1,|t-a|^(-(1:ℝ)/2))≤∫ t in Icc (0:ℝ) 1,1+g t at hb
  rw [integral_add h1 hg.integrableOn,integral_const] at hb
  have heq:(volume (Icc (0:ℝ) 1)).toReal=1:=by rw [Real.volume_Icc];norm_num
  rw [measureReal_def,Measure.restrict_apply_univ,heq,smul_eq_mul,one_mul] at hb
  have hg0:∀ t,0≤g t:=fun t=>originalU05TwoSidedSingular_nonneg851 (t-a)
  refine hb.trans (add_le_add_left (setIntegral_le_integral hg (Eventually.of_forall hg0)) _ |>.trans_eq ?_)
  unfold g
  simp only [sub_eq_add_neg,integral_add_right_eq_self]
#print axioms XuGap.NativeSchwartz.originalU05ShiftedSingular_bound851
end XuGap.NativeSchwartz
