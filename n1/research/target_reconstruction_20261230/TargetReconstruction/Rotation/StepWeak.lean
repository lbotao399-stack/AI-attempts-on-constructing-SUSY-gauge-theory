import TargetReconstruction.Rotation.StepODE

/-! # Conservation against angular test functions -/

namespace TargetReconstruction.Rotation.Step
open Filter Topology MeasureTheory Paper Complex
noncomputable section


open scoped ContDiff

abbrev I4 := Fin 4
abbrev Field := Space → ℂ
abbrev Tensor := I4 → I4 → I4 → I4 → Field
abbrev U : Set Space := {x | x ≠ 0}
lemma opened : IsOpen U := isOpen_ne_fun continuous_id continuous_const

structure Cut (w : Field) : Prop where
  cont : Continuous w
  compact : HasCompactSupport w
  supp : tsupport w ⊆ U

variable {w f : Field}

lemma Cut.int (h : Cut w) (hf : ContinuousOn f U) : Integrable (fun x => w x * f x) := by
  apply (integrableOn_iff_integrable_of_support_subset (s := tsupport w) ?_).mp
  · exact (h.cont.continuousOn.mul (hf.mono h.supp)).integrableOn_compact h.compact
  · intro x hx
    apply subset_closure (s := Function.support w)
    exact left_ne_zero_of_mul (show w x * f x ≠ 0 from hx)

lemma Cut.times (h : Cut w) (hf : Continuous f) : Cut (fun x => w x * f x) :=
  ⟨h.cont.mul hf,h.compact.mul_right, (tsupport_mul_subset_left (f := w) (g := f)).trans h.supp⟩

def dx (i : I4) (f : Field) (x : Space) : ℂ := fderiv ℝ f x (axis i)

lemma Cut.partial (h : Cut w) (hw : ContDiff ℝ ∞ w) (i : I4) : Cut (dx i w) :=
  ⟨(hw.continuous_fderiv (by simp)).clm_apply continuous_const,
    h.compact.fderiv_apply ℝ _,(tsupport_fderiv_apply_subset ℝ _).trans h.supp⟩

lemma smoothDx (hf : ContDiffOn ℝ ∞ f U) (i : I4) : ContinuousOn (dx i f) U :=
  (hf.continuousOn_fderiv_of_isOpen opened (by simp)).clm_apply continuousOn_const

lemma parts (h : Cut w) (hw : ContDiff ℝ ∞ w) (hf : ContDiffOn ℝ ∞ f U) (i : I4) :
    (∫ x, w x * dx i f x) = - ∫ x, dx i w x * f x := by
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    ((h.partial hw i).int hf.continuousOn) (h.int (smoothDx hf i)) (h.int hf.continuousOn)
    (fun x _ => hw.differentiable (by simp) x)
    (fun x hx => (hf.contDiffAt (opened.mem_nhds (h.supp hx))).differentiableAt (by simp))

def unit (x : Space) := ‖x‖⁻¹ • x
def ray (f : Field) (t : ℝ) (x : Space) := f (t • unit x)
def speed (f : Field) (t : ℝ) (x : Space) := fderiv ℝ f (t • unit x) (unit x)

lemma unit_norm {x : Space} (hx : x ∈ U) : ‖unit x‖ = 1 := by
  rw [unit,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)

lemma unit_smooth : ContDiffOn ℝ ∞ unit U :=
  ((show ContDiffOn ℝ ∞ (fun x : Space => ‖x‖) U from
    contDiffOn_id.norm ℝ fun _ h => h).inv fun x h => norm_ne_zero_iff.mpr (show x ≠ 0 from h)).smul contDiffOn_id

lemma scaled {t : ℝ} (ht : 0 < t) {x : Space} (hx : x ∈ U) : t • unit x ∈ U :=
  smul_ne_zero ht.ne' (norm_ne_zero_iff.mp (by rw [unit_norm hx]; simp))

lemma ray_smooth (hf : ContDiffOn ℝ ∞ f U) {t : ℝ} (ht : 0 < t) :
    ContDiffOn ℝ ∞ (ray f t) U :=
  hf.comp ((show ContDiffOn ℝ ∞ (fun _ : Space => t) U from contDiffOn_const).smul unit_smooth) fun _ hx => scaled ht hx

private lemma speed_cont (hf : ContDiffOn ℝ ∞ f U) :
    ContinuousOn (Function.uncurry (speed f)) (Set.Ioi 0 ×ˢ U) := by
  have c := unit_smooth.continuousOn.comp
    (continuousOn_snd : ContinuousOn (@Prod.snd ℝ Space) (Set.Ioi 0 ×ˢ U)) (fun _ h => h.2)
  exact ((hf.continuousOn_fderiv_of_isOpen opened (by simp)).comp
    (continuousOn_fst.smul c) (fun _ h => scaled h.1 h.2)).clm_apply c

private lemma speed_at (hf : ContDiffOn ℝ ∞ f U) {t : ℝ} (ht : 0 < t)
    {x : Space} (hx : x ∈ U) : HasDerivAt (fun s => ray f s x) (speed f t x) t := by
  have d := ((hf.contDiffAt (opened.mem_nhds (scaled ht hx))).differentiableAt
    (by simp)).hasFDerivAt
  simpa [one_smul, Function.comp_def, speed, ray] using
    d.comp_hasDerivAt t ((hasDerivAt_id' t).smul_const (unit x))
def moment (w f : Field) (t : ℝ) := ∫ x, w x * ray f t x

lemma moment_deriv (h : Cut w) (hf : ContDiffOn ℝ ∞ f U) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (moment w f) (∫ x, w x * speed f t x) t := by
  let s := Set.Icc (t / 2) (t + 1)
  have hs : s ∈ 𝓝 t := Icc_mem_nhds (by linarith) (by linarith)
  have pos : s ⊆ Set.Ioi 0 := fun _ a => lt_of_lt_of_le (half_pos ht) a.1
  have c : ContinuousOn (speed f t) U :=
    (speed_cont hf).comp (continuousOn_const.prodMk continuousOn_id) (fun _ hx => ⟨ht,hx⟩)
  obtain ⟨A,ha⟩ := (isCompact_Icc.prod (show IsCompact (tsupport w) from h.compact)
    (s := s)).exists_bound_of_continuousOn
      ((speed_cont hf).mono (Set.prod_mono pos h.supp))
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun r x => w x * ray f r x) (F' := fun r x => w x * speed f r x)
    (bound := fun x => ‖w x‖ * A) hs ?_ (h.int (ray_smooth hf ht).continuousOn)
    (h.int c).aestronglyMeasurable ?_
    ((h.cont.integrable_of_hasCompactSupport h.compact).norm.mul_const A) ?_).2
  · filter_upwards [hs] with r hr using (h.int (ray_smooth hf (pos hr)).continuousOn).aestronglyMeasurable
  · refine ae_of_all _ fun x r hr => ?_
    by_cases e : w x = 0
    · simp [e]
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (ha (r,x) ⟨hr,subset_closure e⟩) (norm_nonneg _)
  · refine ae_of_all _ fun x r hr => ?_
    by_cases e : w x = 0
    · simp [e]; exact hasDerivAt_const _ _
    exact (speed_at hf (pos hr) (h.supp (subset_closure e))).const_mul _

lemma line (x : Space) (i : I4) :
    HasDerivAt (fun t : ℝ => x + t • axis i) (axis i) 0 := by
  simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const (axis i)).const_add x

lemma along {x : Space} (hf : DifferentiableAt ℝ f x) (i : I4) :
    HasDerivAt (fun s : ℝ => f (x + s • axis i)) (dx i f x) 0 :=
  hf.hasFDerivAt.comp_hasDerivAt_of_eq 0 (line x i) (by simp)

private lemma shift {x : Space} (hx : x ∈ U) (i : I4) (t : ℝ) :
    HasDerivAt (fun s : ℝ => t • unit (x + s • axis i))
      ((t / ‖x‖) • axis i - (t * x i / ‖x‖^2) • unit x) 0 := by
  have hn := norm_pos_iff.mpr (show x ≠ 0 from hx)
  have d := (line x i).norm_sq.sqrt (by simpa using pow_ne_zero 2 hn.ne')
  simp only [zero_smul,add_zero,Real.sqrt_sq (norm_nonneg _),axis,
    EuclideanSpace.inner_single_right, starRingEnd_apply, star_trivial, one_mul] at d
  apply HasDerivAt.congr_deriv (((d.inv (by simpa using hn.ne')).smul (line x i)).const_smul t)
  simp only [Pi.inv_apply, zero_smul, add_zero,unit,smul_add, smul_smul]
  rw [sub_eq_add_neg, ← neg_smul]
  congr 2
  all_goals field_simp

lemma radial_dx (hf : ContDiffOn ℝ ∞ f U) {t : ℝ} (ht : 0 < t)
    {x : Space} (hx : x ∈ U) (i : I4) :
    (‖x‖ : ℂ)^2 * dx i (ray f t) x + x i * (t : ℂ) * speed f t x =
      (t : ℂ) * ‖x‖ * dx i f (t • unit x) := by
  have d := ((hf.contDiffAt (opened.mem_nhds (scaled ht hx))).differentiableAt
    (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0 (shift hx i t) (by simp)
  have e := along (((ray_smooth hf ht).contDiffAt (opened.mem_nhds hx)).differentiableAt
    (by simp)) i
  rw [e.unique d]
  simp only [map_sub, map_smul, real_smul, ofReal_div, ofReal_mul, ofReal_pow, speed, dx]
  have hn : (‖x‖ : ℂ) ≠ 0 := ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hx)
  field_simp
  ring

def coord (w : Field) (i : I4) (x : Space) : ℂ := w x * x i
def mass (w : Field) (x : Space) : ℂ := w x * (‖x‖ : ℂ)^2

lemma Cut.coord (h : Cut w) (i : I4) : Cut (Step.coord w i) := h.times (by fun_prop)
lemma Cut.mass (h : Cut w) : Cut (Step.mass w) := h.times (by fun_prop)
lemma mass_diff (hw : ContDiff ℝ ∞ w) : ContDiff ℝ ∞ (mass w) := by
  unfold mass
  simp only [ ← ofReal_pow]
  exact hw.mul (ofRealCLM.contDiff.comp (contDiff_norm_sq ℝ))

lemma weak {K : Tensor} (h : StressPair K) (j k l : I4) (hc : Cut w) (hw : ContDiff ℝ ∞ w)
    {q : ℕ} {P Q : Test} (d : Dual q P Q) :
    ∑ i, P (moment (coord w i) (K i j k l)) =
      ∑ i, Q (moment (dx i (mass w)) (K i j k l)) := by
  let F (i : I4) := K i j k l
  let B (i : I4) (t : ℝ) := ∫ x, coord w i x * speed (F i) t x
  have rel (i : I4) : P (moment (coord w i) (F i)) =
      Q (fun t : ℝ => (t : ℂ) * B i t) := by
    refine d.rel _ _ ⟨moment (coord w i) (F i), B i, ?_, by simpa using Small.zero q,
      by simpa using Small.zero q⟩
    filter_upwards [eventually_gt_atTop 0] with t ht using
      moment_deriv (hc.coord i) (h.smooth i j k l) ht
  change ∑ i, P (moment (coord w i) (F i)) = ∑ i, Q (moment (dx i (mass w)) (F i))
  simp_rw [rel]
  rw [← map_sum, ← map_sum, ← sub_eq_zero, ← map_sub]
  apply d.right
  refine ⟨0,le_rfl,?_⟩
  filter_upwards [eventually_gt_atTop 0] with t ht
  simp only [Pi.sub_apply, Finset.sum_apply, zero_div, norm_le_zero_iff, ← Finset.sum_sub_distrib]
  have c (i : I4) : ContinuousOn (speed (F i) t) U :=
    (speed_cont (h.smooth i j k l)).comp (continuousOn_const.prodMk continuousOn_id)
      (fun _ hx => ⟨ht,hx⟩)
  have i₁ (i : I4) := ((hc.coord i).int (c i)).const_mul (t : ℂ)
  have i₂ (i : I4) := hc.mass.int (smoothDx (ray_smooth (h.smooth i j k l) ht) i)
  have a (i : I4) : (t : ℂ) * B i t - moment (dx i (mass w)) (F i) t =
      ∫ x, ((t : ℂ) * (coord w i x * speed (F i) t x) +
        mass w x * dx i (ray (F i) t) x) := by
    rw [integral_add (i₁ i) (i₂ i), integral_const_mul,
      parts hc.mass (mass_diff hw) (ray_smooth (h.smooth i j k l) ht), sub_eq_add_neg]
    rfl
  simp_rw [a]
  have hi (i : I4) : Integrable (fun x => (t : ℂ) * (coord w i x * speed (F i) t x) +
      mass w x * dx i (ray (F i) t) x) := (i₁ i).add (i₂ i)
  rw [← integral_finsetSum _ (fun i _ => hi i)]
  refine (integral_congr_ae (ae_of_all _ ?_)).trans (integral_zero _ _)
 
  intro x
  by_cases hx : x ∈ U
  · have cons := h.conserved j k l _ (scaled ht hx)
    have e (i : I4) := (along (((h.smooth i j k l).contDiffAt
      (opened.mem_nhds (scaled ht hx))).differentiableAt (by simp)) i).deriv
    simp_rw [e] at cons
    rw [← mul_zero (w x * (t : ℂ) * ‖x‖), ← cons, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [F,coord,mass]
    linear_combination w x * radial_dx (h.smooth i j k l) ht hx i
  · have z : w x = 0 := by
      by_contra hz
      exact hx (hc.supp (subset_closure hz))
    simp [coord,mass,z]
