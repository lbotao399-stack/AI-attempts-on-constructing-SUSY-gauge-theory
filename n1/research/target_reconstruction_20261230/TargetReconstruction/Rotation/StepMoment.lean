import TargetReconstruction.Rotation.StepPoly

/-! # Passing angular moments to quadratic forms -/

namespace TargetReconstruction.Rotation.Step
open Filter Topology MeasureTheory Paper Complex
noncomputable section


open scoped ContDiff
variable {K : Tensor} {q : ℕ}

def slice (f : Field) (x : Space) : R := fun r => f (r • x)

private lemma approx_field (h : StressPair K) (a : Approx K q) (i j k l : I4) :
    ∃ (A : M → R) (C : ℝ), 0 ≤ C ∧ ∀ t : ℝ, 1 ≤ t → ∀ x : Space, ‖x‖ = 1 →
      ‖slice (K i j k l) x t - form (fun p => A p t) x‖ ≤ C / t^q := by
  obtain ⟨C,hC⟩ := a
  have ht (t : ℝ) (ht : 1 ≤ t) : ∃ b : Coeff, ∀ x : Space, ‖x‖ = 1 →
      ‖slice (K i j k l) x t - form b x‖ ≤ |C| / t^q := by
    obtain ⟨p,hp,e⟩ := hC i j k l t ht
    obtain ⟨b,hb⟩ := even_form p hp t
    refine ⟨b,fun x hx => ?_⟩
    have pos : 0 < t := by linarith
    have norm : ‖t • x‖ = t := by simp [norm_smul,hx,abs_of_pos pos]
    have ne : t • x ≠ 0 := norm_ne_zero_iff.mp (norm.symm ▸ pos.ne')
    have e₁ := e _ norm
    have e₂ := e (-(t • x)) (by rwa [norm_neg])
    rw [← evenK h _ _ _ _ ne] at e₂
    unfold slice
    rw [hb x hx, show ∀ u v w : ℂ, u - (v+w)/2 = ((u-v)+(u-w))/2 from by intros;ring,
      norm_div, Complex.norm_ofNat]
    apply (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr
    apply (norm_add_le _ _).trans
    have hh : C / t^q ≤ |C| / t^q := div_le_div_of_nonneg_right (le_abs_self _) (by positivity)
    rw [mul_two]
    exact add_le_add (e₁.trans hh) (e₂.trans hh)
  choose! b hb using ht
  exact ⟨fun p t => b t p, |C|,abs_nonneg _,hb⟩

lemma form_smooth (a : Coeff) : ContDiff ℝ ∞ (form a) := by
  have h (i : I4) : ContDiff ℝ ∞ (fun x : Space => (x i : ℂ)) :=
    ofRealCLM.contDiff.comp (EuclideanSpace.proj i (𝕜 := ℝ) (ι := I4)).contDiff
  exact ContDiff.sum fun p _ => ((h p.1).mul (h p.2)).mul contDiff_const

lemma form_scale (a : Coeff) (t : ℝ) (x : Space) :
    form a (t • x) = (t : ℂ)^2 * form a x := by
  simp only [form, mono,PiLp.smul_apply,smul_eq_mul,ofReal_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intros
  ring

lemma form_unit (a : Coeff) (x : Space) :
    form a (unit x) = form a x / (‖x‖ : ℂ)^2 := by
  rw [unit,form_scale,ofReal_inv,inv_pow,div_eq_inv_mul]

lemma form_sum (a : M → R) (L : Test) (x : Space) :
    L (fun t => form (fun p => a p t) x) = form (fun p => L (a p)) x := by
  rw [show (fun t => form (fun p => a p t) x) = ∑ p, mono p x • a p from by
    ext1 t; simp [form,Finset.sum_apply]]
  simp [form]

private lemma int_form {w : Field} (hw : Cut w) (a : Coeff) :
    (∫ x, w x * form a (unit x)) = ∑ p, (∫ x, w x * mono p (unit x)) * a p := by
  have hi (p : M) : ContinuousOn (fun x => mono p (unit x)) U :=
    (show Continuous (mono p) by unfold mono; fun_prop).comp_continuousOn unit_smooth.continuousOn
  simp only [form, Finset.mul_sum, ← mul_assoc]
  rw [integral_finsetSum _ (fun p _ => (hw.int (hi p)).mul_const (a p))]
  simp_rw [integral_mul_const]

def Kills (q : ℕ) (L : Test) := ∀ ⦃f⦄, Small q f → L f = 0

structure Model (f : Field) (L : Test) (a : Coeff) : Prop where
  point : ∀ x : Space, ‖x‖ = 1 → L (slice f x) = form a x
  avg : ∀ w, Cut w → L (moment w f) = ∫ x, w x * form a (unit x)

lemma model (h : StressPair K) (a : Approx K q) (L : Test) (hl : Kills q L) (i j k l : I4) :
    ∃ b, Model (K i j k l) L b := by
  obtain ⟨A,C,hC,e⟩ := approx_field h a i j k l
  refine ⟨fun p => L (A p),?_,?_⟩
  · intro x hx
    rw [← form_sum, ← sub_eq_zero, ← map_sub]
    exact hl ⟨C,hC,(eventually_ge_atTop 1).mono fun r hr => e r hr x hx⟩
  intro w hw
  let B (t : ℝ) := ∫ x, w x * form (fun p => A p t) (unit x)
  have m : L B = ∫ x, w x * form (fun p => L (A p)) (unit x) := by
    rw [int_form hw, show B = ∑ p, (∫ x, w x * mono p (unit x)) • A p from by
      ext1 t; simp [B, int_form hw, Finset.sum_apply]]
    simp
  rw [← m, ← sub_eq_zero, ← map_sub]
  apply hl
  have iw := hw.cont.integrable_of_hasCompactSupport (μ := volume) hw.compact
  refine ⟨(∫ x, ‖w x‖) * C, mul_nonneg (by positivity) hC,?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
  have pos : 0 < t := by linarith
  have hi := hw.int (ray_smooth (h.smooth i j k l) pos).continuousOn
  have hj := hw.int ((form_smooth (fun p => A p t)).continuous.comp_continuousOn
    unit_smooth.continuousOn)
  simp only [Function.comp_apply] at hj
  simp only [Pi.sub_apply, moment,B]
  rw [← integral_sub hi hj, mul_div_assoc, ← integral_mul_const]
  refine (norm_integral_le_integral_norm _).trans
    (integral_mono (hi.sub hj).norm (iw.norm.mul_const _) ?_)
  intro x
  change ‖w x * _ - w x * _‖ ≤ _
  rw [← mul_sub, norm_mul]
  by_cases hx : w x = 0
  · simp [hx]
  exact mul_le_mul_of_nonneg_left (e t ht _ (unit_norm (hw.supp (subset_closure hx)))) (norm_nonneg _)

def mixed (f : Field) (x y : Space) := f (x+y) - f x - f y

lemma form_expand (a : Coeff) (x y : Space) (t : ℝ) :
    form a (x + t • y) = form a x + (t : ℂ) * mixed (form a) x y + (t : ℂ)^2 * form a y := by
  simp only [mixed,form,Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p _
  simp [mono]
  ring

lemma mixed_add (a : Coeff) (x y z : Space) :
    mixed (form a) (x+y) z = mixed (form a) x z + mixed (form a) y z := by
  simp only [mixed,form,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p _
  simp [mono]
  ring

lemma form_dx (a : Coeff) (x : Space) (i : I4) :
    dx i (form a) x = mixed (form a) x (axis i) := by
  have h := along ((form_smooth a).differentiable (by simp) x) i
  simp_rw [form_expand] at h
  have d := (hasDerivAt_id' (0 : ℝ)).ofReal_comp
  simpa using h.unique (((d.mul_const (mixed (form a) x (axis i))).const_add
    (form a x)).add ((d.pow 2).mul_const (form a (axis i))))

def onSphere (a : Coeff) (x : Space) := form a (unit x)
lemma sphere_smooth (a : Coeff) : ContDiffOn ℝ ∞ (onSphere a) U :=
  (form_smooth a).comp_contDiffOn unit_smooth

lemma sphere_dx (a : Coeff) {x : Space} (hx : x ∈ U) (i : I4) :
    (‖x‖ : ℂ)^2 * dx i (onSphere a) x = mixed (form a) x (axis i) -
      2 * x i * onSphere a x := by
  have d := along (((sphere_smooth a).contDiffAt (opened.mem_nhds hx)).differentiableAt
    (by simp)) i
  unfold onSphere at d
  simp_rw [form_unit] at d
  have n := (line x i).norm_sq.ofReal_comp
  simp only [ofReal_pow, zero_smul,add_zero,axis,EuclideanSpace.inner_single_right,
    starRingEnd_apply,star_trivial,one_mul,ofReal_mul,ofReal_ofNat] at n
  have hn : (‖x‖ : ℂ) ≠ 0 := ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hx)
  have e := (along ((form_smooth a).differentiable (by simp) x) i).div n
    (by simpa using pow_ne_zero 2 hn)
  have r := d.unique e
  simp only [zero_smul, add_zero, form_dx] at r
  unfold onSphere
  simp_rw [form_unit]
  rw [r]
  field_simp
  <;> ring

lemma testing {p q : I4 → Coeff}
    (h : ∀ w, Cut w → ContDiff ℝ ∞ w →
      ∑ i, (∫ x, coord w i x * onSphere (p i) x) =
      ∑ i, (∫ x, dx i (mass w) x * onSphere (q i) x))
    {x : Space} (hx : x ∈ U) :
    ∑ i, ((x i : ℂ) * onSphere (p i) x + (‖x‖ : ℂ)^2 * dx i (onSphere (q i)) x) = 0 := by
  let F (i : I4) (x : Space) := (x i : ℂ) * onSphere (p i) x +
    (‖x‖ : ℂ)^2 * dx i (onSphere (q i)) x
  have c (i : I4) : ContinuousOn (F i) U :=
    ((show Continuous (fun x : Space => (x i : ℂ)) by fun_prop).continuousOn.mul
      (sphere_smooth _).continuousOn).add
       ((show Continuous (fun x : Space => (‖x‖ : ℂ)^2) by fun_prop).continuousOn.mul
         (smoothDx (sphere_smooth _) i))
  have cf : ContinuousOn (fun x => ∑ i, F i x) U := continuousOn_finsetSum _ fun i _ => c i
  refine Measure.eqOn_open_of_ae_eq (μ := volume) ?_ opened cf
    (continuousOn_const (c := (0 : ℂ))) hx
  rw [EventuallyEq,ae_restrict_iff' opened.measurableSet]
  refine opened.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    (cf.locallyIntegrableOn opened.measurableSet) ?_
  intro g hg hg' hu
  let w : Field := fun x => g x
  have hw : ContDiff ℝ ∞ w := ofRealCLM.contDiff.comp hg
  have hc : Cut w := ⟨hw.continuous,hg'.comp_left (g := ofReal) (by simp), by
    apply Set.Subset.trans _ hu
    exact closure_mono fun x hx => fun e => hx (by simp [w,e])⟩
  have hi (i : I4) : (∫ x, w x * F i x) = (∫ x, coord w i x * onSphere (p i) x) -
      (∫ x, dx i (mass w) x * onSphere (q i) x) := by
    rw [sub_eq_add_neg,← parts hc.mass (mass_diff hw) (sphere_smooth _),
      ← integral_add ((hc.coord i).int (sphere_smooth _).continuousOn)
        (hc.mass.int (smoothDx (sphere_smooth _) i))]
    apply integral_congr_ae
    exact ae_of_all _ fun y => by simp only [F,mass,coord];ring
  simp only [real_smul, Finset.mul_sum]
  rw [integral_finsetSum _ (fun i _ => hc.int (c i))]
  simp_rw [hi]
  rw [Finset.sum_sub_distrib, h w hc hw, sub_self]
