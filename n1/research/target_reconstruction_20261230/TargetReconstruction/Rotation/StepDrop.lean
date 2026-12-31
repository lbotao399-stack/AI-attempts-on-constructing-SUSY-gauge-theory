import TargetReconstruction.Rotation.StepCoeff

/-! # Eliminating the quadratic radial mode -/

namespace TargetReconstruction.Rotation.Step
open Filter Topology MeasureTheory Paper Complex
noncomputable section


variable {q : ℕ} {f g v : R}

def Gone (f : R) := Tendsto f atTop (𝓝 0)
lemma Gone.add (h : Gone f) (k : Gone g) : Gone (f + g) := by
  unfold Gone at *
  simpa using! h.add k
lemma Gone.sub (h : Gone f) (k : Gone g) : Gone (f - g) := by
  unfold Gone at *
  simpa using! h.sub k
lemma Gone.mul (h : Gone f) (c : ℂ) : Gone (c • f) := by
  unfold Gone at *
  simpa using! h.const_smul c
lemma Gone.sum {s : Finset I4} {u : I4 → R} (h : ∀ i ∈ s, Gone (u i)) :
    Gone (∑ i ∈ s, u i) := by
  unfold Gone at *
  rw [show (∑ i ∈ s, u i) = fun t => ∑ i ∈ s, u i t from by ext1 t; simp]
  simpa using tendsto_finsetSum s (a := fun _ => (0 : ℂ)) h

private lemma slow (hq : 1 ≤ q) (h : Euler q f g) (hg : Gone g) :
    ∃ C : ℝ, ∀ᶠ t in atTop, ‖f t‖ ≤ C + t := by
  obtain ⟨F,G,d,a,b⟩ := h
  have hg' : Gone (fun t : ℝ => (t : ℂ) * G t) := by
    simpa using hg.sub (show Gone _ from b.limit hq)
  have small {u : R} (h : Gone u) : ∀ᶠ t in atTop, ‖u t‖ ≤ 1 := by
    exact (show Tendsto _ _ _ from h).norm.eventually (ge_mem_nhds (by simp))
  obtain ⟨r,hr⟩ := eventually_atTop.1
    (d.and ((small hg').and (eventually_ge_atTop (1 : ℝ))))
  refine ⟨1+‖F r‖,?_⟩
  filter_upwards [eventually_ge_atTop r,small (a.limit hq)] with t ht e
  have le (x : ℝ) (hx : x ∈ Set.Ico r t) : ‖G x‖ ≤ 1 := by
    have k := (hr x hx.1).2.1
    rw [norm_mul,norm_real,Real.norm_eq_abs] at k
    exact (le_mul_of_one_le_left (norm_nonneg _) (((hr x hx.1).2.2).trans (le_abs_self _))).trans k
  have l := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun x hx => (hr x hx.1).1.hasDerivWithinAt) le t ⟨ht,le_rfl⟩
  rw [Pi.sub_apply] at e
  have := (hr r le_rfl).2.2
  calc
    _ = ‖f t - F t + (F t - F r) + F r‖ := by congr 1;abel
    _ ≤ 1 + 1 * (t-r) + ‖F r‖ :=
      (norm_add_le _ _).trans (add_le_add_left ((norm_add_le _ _).trans (add_le_add e l)) _)
    _ ≤ _ := by linarith

lemma remove (hq : 1 ≤ q) (hf : Gone f) (hv : Gone v)
    (h : ∀ P Q, Dual q P Q → P f = Q g)
    (k : ∀ P Q, Dual q P Q → C P Q g = C P Q v) :
    ∀ P Q, Dual q P Q → P f = Q v := by
  let u := g - v
  have e (P Q) (d : Dual q P Q) : P u = 2 * Q u := by
    have a := k P Q d
    simp only [u,map_sub]
    simp only [C_apply] at a
    linear_combination a
  have s : Euler q (u - (2 : ℂ) • f) ((-2 : ℂ) • v) := by
    apply duality
    intro P Q d
    rw [map_sub,map_smul,map_smul,e P Q d,h P Q d]
    simp [u]
    <;> ring
  obtain ⟨M,m⟩ := slow hq s (hv.mul _)
  have sm : Small q u := by
    apply homogeneous hq 2 (duality fun P Q d => by simpa using e P Q d)
    have ht : Tendsto (fun t : ℝ => (M+1)/t^2 + 1/t) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := M+1) |>.div_atTop
        (tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0))).add
        (tendsto_const_nhds (x := (1:ℝ)) |>.div_atTop tendsto_id)
    refine squeeze_zero_norm' ?_ ht
    have ht' : ∀ᶠ t in atTop, ‖((2 : ℂ) • f) t‖ ≤ 1 :=
      (show Tendsto ((2 : ℂ) • f) _ _ from hf.mul _).norm.eventually (ge_mem_nhds (by simp))
    filter_upwards [m,ht',eventually_gt_atTop 0] with t a b c
    rw [norm_div,norm_pow,norm_real,Real.norm_eq_abs,abs_of_pos c]
    rw [Pi.sub_apply] at a
    rw [show (M+1)/t^2 + 1/t = (M+t+1)/t^2 by field_simp;ring]
    gcongr
    exact (norm_le_norm_sub_add _ _).trans (add_le_add a b)
  intro P Q d
  rw [h P Q d]
  exact sub_eq_zero.mp (by rw [← map_sub];exact d.right sm)

lemma closed (hq : 1 ≤ q) (hf : Gone f)
    (h : ∀ P Q, Dual q P Q → P f = Q g)
    (k : ∀ P Q, Dual q P Q → C P Q g = 0) : Small q f := by
  apply flat hq _ hf
  simpa using remove hq hf (v := 0) tendsto_const_nhds h (by simpa using k)

lemma decreasing (hf : Small q f) (h : Euler q f g)
    (hg : ∀ x y : ℝ, 0 < x → x ≤ y → ‖g y‖ ≤ (g x).re) : Small q g := by
  obtain ⟨F,G,d,a,b⟩ := h
  obtain ⟨B,hB,e⟩ := b
  obtain ⟨M,hM,m⟩ := (show Small q F by simpa using hf.sub a)
  obtain ⟨r,hr⟩ := eventually_atTop.1 (d.and (m.and e))
  refine ⟨(B + 4*M)*2^q,by positivity,?_⟩
  filter_upwards [eventually_gt_atTop 0,eventually_ge_atTop (2*r)] with t ht tr
  let s := t/2
  have hs : 0 < s := half_pos ht
  have st : s < t := half_lt_self ht
  have rs : r ≤ s := by unfold s;linarith
  have hd (x : ℝ) (hx : s ≤ x) :
      HasDerivAt (fun y => (F y).re) (G x).re x :=
    reCLM.hasFDerivAt.comp_hasDerivAt x (hr x (rs.trans hx)).1
  obtain ⟨x,hx,hG⟩ := exists_hasDerivAt_eq_slope _ _
    st (fun x hx => (hd x hx.1).continuousAt.continuousWithinAt)
      (fun x hx => hd x hx.1.le)
  have xp := hs.trans hx.1
  have hgx := (hr x (rs.trans hx.1.le)).2.2
  rw [Pi.sub_apply] at hgx
  have re := (Complex.re_le_norm _).trans hgx
  simp only [sub_re,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero] at re
  have l : B / x^q ≤ B / s^q := by gcongr;exact hx.1.le
  have mb (y : ℝ) (hy : s ≤ y) : ‖F y‖ ≤ M / s^q :=
    ((hr y (rs.trans hy)).2.1).trans (by gcongr)
  have k : (F t).re - (F s).re ≤ 2 * (M/s^q) := by
    rw [← sub_re]
    exact (Complex.re_le_norm _).trans ((norm_sub_le _ _).trans
      (by rw [two_mul];exact add_le_add (mb t st.le) (mb s le_rfl)))
  have z : x * (G x).re ≤ 4 * (M/s^q) := by
    rw [hG,← mul_div_assoc,div_le_iff₀ (by linarith : 0 < t-s)]
    apply (mul_le_mul_of_nonneg_left k xp.le).trans
    have : 0 ≤ M/s^q := by positivity
    have u : 2 * x ≤ 4 * (t-s) := by unfold s; linarith [hx.2]
    nlinarith [mul_le_mul_of_nonneg_right u this]
  have eq : (B+4*M)*2^q / t^q = B/s^q + 4*(M/s^q) := by
    unfold s
    rw [div_pow]
    field_simp
    <;> ring
  rw [eq]
  linarith [hg x t xp hx.2.le]
