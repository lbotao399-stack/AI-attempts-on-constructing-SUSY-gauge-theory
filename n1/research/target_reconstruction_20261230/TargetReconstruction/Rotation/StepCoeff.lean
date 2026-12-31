import TargetReconstruction.Rotation.StepMoment

/-! # Axis and mixed coefficients of the conservation law -/

namespace TargetReconstruction.Rotation.Step
open Filter Topology MeasureTheory Paper Complex
noncomputable section


variable {K : Tensor} {q : ℕ} {P Q : Test}

def prof (f : Field) (x : Space) : R := (‖x‖ : ℂ)^2 • slice f (unit x)
def A (f : Field) (i : I4) := slice f (axis i)
def Y (f : Field) (i j : I4) := prof f (axis i + axis j) - A f i - A f j
def val (L : Test) (f : Field) (x : Space) := L (prof f x)
def C (P Q : Test) : Test := P - (2 : ℂ) • Q
lemma C_apply (f : R) : C P Q f = P f - 2 * Q f := rfl

lemma prof_axis (f : Field) (i : I4) : prof f (axis i) = A f i := by
  simp [prof,unit,A,axis]

lemma val_axis (L : Test) (f : Field) (i : I4) : val L f (axis i) = L (A f i) := by
  rw [val,prof_axis]

lemma val_mixed (L : Test) (f : Field) (i j : I4) :
    mixed (val L f) (axis i) (axis j) = L (Y f i j) := by
  simp [mixed,val,Y,prof_axis]

lemma Model.full {f : Field} {L : Test} {a : Coeff} (m : Model f L a) :
    val L f = form a := by
  ext1 x
  by_cases hx : x = 0
  · simp [hx,val,prof,form,mono]
  rw [val,prof,map_smul,smul_eq_mul,m.point _ (unit_norm hx),form_unit]
  have hn : (‖x‖ : ℂ) ≠ 0 := ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hx)
  field_simp

lemma value_form (h : StressPair K) (a : Approx K q) {L : Test} (hl : Kills q L)
    (i j k l : I4) : ∃ b, val L (K i j k l) = form b := by
  obtain ⟨b,m⟩ := model h a L hl i j k l
  exact ⟨b,m.full⟩

lemma Dual.killC (d : Dual q P Q) : Kills q (C P Q) := fun _ hf => by
  rw [C_apply,d.left hf,d.right hf];ring

def trace (L : Test) (F : I4 → Field) (x : Space) :=
  ∑ i, mixed (val L (F i)) x (axis i)

lemma law (h : StressPair K) (a : Approx K q) (d : Dual q P Q)
    (j k l : I4) (x : Space) :
    (∑ i, (x i : ℂ) * val (C P Q) (K i j k l) x) +
      (‖x‖ : ℂ)^2 * trace Q (fun i => K i j k l) x = 0 := by
  by_cases hx : x = 0
  · simp [hx]
  choose p hp using fun i => model h a P (fun _ => d.left) i j k l
  choose b hb using fun i => model h a Q (fun _ => d.right) i j k l
  have e := testing (p := p) (q := b) (fun w hw hd => by
    have u := weak h j k l hw hd d
    simp_rw [fun i => (hp i).avg _ (hw.coord i),
      fun i => (hb i).avg _ (hw.mass.partial (mass_diff hd) i)] at u
    exact u) (show x ∈ U from hx)
  rw [trace,Finset.mul_sum,← Finset.sum_add_distrib]
  rw [← mul_zero ((‖x‖ : ℂ)^2), ← e, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have vp (L : Test) (c : Coeff) (m : Model (K i j k l) L c) :
      L (prof (K i j k l) x) = (‖x‖ : ℂ)^2 * onSphere c x := by
    rw [prof,map_smul,smul_eq_mul,m.point _ (unit_norm hx)]
    rfl
  rw [sphere_dx _ hx, (hb i).full]
  unfold val
  rw [C_apply, vp _ _ (hp i), vp _ _ (hb i)]
  ring

lemma axis_law (h : StressPair K) (a : Approx K q) (d : Dual q P Q)
    (j k l i : I4) :
    C P Q (A (K i j k l) i) + ∑ m, Q (Y (K m j k l) i m) = 0 := by
  have e := law h a d j k l (axis i)
  rw [Finset.sum_eq_single i] at e
  · simp only [trace,val_mixed,val_axis] at e
    simpa [axis] using e
  · intro m _ hm
    simp [axis,hm]
  · simp

private lemma sq_add (i : I4) (x : Space) (t : ℝ) :
    (‖x + t • axis i‖ : ℂ)^2 = (‖x‖ : ℂ)^2 + 2 * (x i : ℂ) * t + t^2 := by
  rw [← norm_sum, ← norm_sum]
  simp only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,ofReal_add,ofReal_mul,add_sq,
    Finset.sum_add_distrib]
  simp [axis,apply_ite ofReal,ite_mul,mul_ite,ite_pow,add_mul]
  <;> ring

private lemma pair_aux (h : StressPair K) (a : Approx K q) (d : Dual q P Q)
    (j k l b : I4) (x : Space) (t : ℝ) (hx : x b = 0) :
    let F := fun i => K i j k l
    let V := fun i => val (C P Q) (F i)
    (∑ i, (x i : ℂ) * (V i x + (t : ℂ) * mixed (V i) x (axis b) + t^2 * V i (axis b))) +
      t * (V b x + (t : ℂ) * mixed (V b) x (axis b) + t^2 * V b (axis b)) +
      ((‖x‖ : ℂ)^2 + t^2) * (trace Q F x + t * trace Q F (axis b)) = 0 := by
  intro F V
  have e := law h a d j k l (x + t • axis b)
  have td : trace Q F (x + t • axis b) = trace Q F x + (t : ℂ) * trace Q F (axis b) := by
    simp only [trace,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    obtain ⟨u,hu⟩ := value_form h a (L := Q) (fun _ => d.right) i j k l
    simp only [F,hu,mixed,form,Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro p _
    simp only [mono,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,ofReal_add,ofReal_mul]
    ring
  have ve (i : I4) : V i (x + t • axis b) =
      V i x + (t : ℂ) * mixed (V i) x (axis b) + t^2 * V i (axis b) := by
    obtain ⟨u,hu⟩ := value_form h a d.killC i j k l
    simp only [V,F,hu,form_expand]
  change (∑ i, ((x + t • axis b) i : ℂ) * V i (x + t • axis b)) +
    (‖x + t • axis b‖ : ℂ)^2 * trace Q F (x + t • axis b) = 0 at e
  rw [td,sq_add,hx] at e
  simp only [ve,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,ofReal_add,ofReal_mul,add_mul,
    Finset.sum_add_distrib,ofReal_zero,mul_zero,zero_mul,add_zero] at e
  simpa [axis,apply_ite ofReal,ite_mul,mul_ite,ite_pow,add_mul] using e

private lemma odd_law (h : StressPair K) (a : Approx K q) (d : Dual q P Q)
    (j k l b : I4) (x : Space) (hx : x b = 0) :
    (∑ i, (x i : ℂ) * mixed (val (C P Q) (K i j k l)) x (axis b)) +
      val (C P Q) (K b j k l) x - (‖x‖ : ℂ)^2 * C P Q (A (K b j k l) b) = 0 := by
  have e := pair_aux h a d j k l b x 1 hx
  have u := pair_aux h a d j k l b x (-1) hx
  have v := axis_law h a d j k l b
  simp only [ofReal_neg,ofReal_one,trace,val_mixed,mul_add,Finset.sum_add_distrib,
    one_mul, neg_mul, mul_neg,Finset.sum_neg_distrib, neg_sq,one_pow,val_axis] at e u
  linear_combination (e-u)/2 - ((‖x‖ : ℂ)^2+1) * v

lemma pair_law (h : StressPair K) (a : Approx K q) (d : Dual q P Q)
    (j k l : I4) {b i : I4} (bi : b ≠ i) :
    C P Q (Y (K i j k l) i b) =
      C P Q (A (K b j k l) b) - C P Q (A (K b j k l) i) := by
  have e := odd_law h a d j k l b (axis i) (by simp [axis,bi])
  rw [Finset.sum_eq_single i] at e
  · simp only [val_mixed,val_axis] at e
    have en : ‖axis i‖ = 1 := by simp [axis]
    have ei : axis i i = 1 := by simp [axis]
    rw [en,ei,ofReal_one] at e
    linear_combination e
  · intro m _ hm
    simp [axis,hm]
  · simp

lemma triple (h : StressPair K) (a : Approx K q) (d : Dual q P Q)
    (j k l : I4) {b i m : I4} (bi : b ≠ i) (bm : b ≠ m) (im : i ≠ m) :
    C P Q (Y (K i j k l) m b) + C P Q (Y (K m j k l) i b) +
      C P Q (Y (K b j k l) i m) = 0 := by
  have e := odd_law h a d j k l b (axis i + axis m) (by simp [axis,bi,bm])
  have u := odd_law h a d j k l b (axis i) (by simp [axis,bi])
  have v := odd_law h a d j k l b (axis m) (by simp [axis,bm])
  have mix (s : I4) : mixed (val (C P Q) (K s j k l)) (axis i + axis m) (axis b) =
      mixed (val (C P Q) (K s j k l)) (axis i) (axis b) +
      mixed (val (C P Q) (K s j k l)) (axis m) (axis b) := by
    obtain ⟨z,hz⟩ := value_form h a d.killC s j k l
    rw [hz,mixed_add]
  have en : (‖axis i + axis m‖ : ℂ)^2 = 2 := by
    simpa [axis,im.symm,one_add_one_eq_two] using sq_add m (axis i) 1
  rw [en] at e
  simp only [mix,PiLp.add_apply,ofReal_add,add_mul,mul_add,Finset.sum_add_distrib] at e
  have z (r : I4) (g : I4 → ℂ) : ∑ s, (axis r s : ℂ) * g s = g r := by
    simp [axis,apply_ite ofReal,ite_mul]
  simp only [z,val_mixed,show ∀ r, ‖axis r‖ = 1 from by simp [axis],ofReal_one] at e u v
  have w := val_mixed (C P Q) (K b j k l) i m
  unfold mixed at w
  linear_combination e-u-v-w
