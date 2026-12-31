import TargetReconstruction.Rotation.SplitMass

/-! Polarization and a bound for the mixed term off the atom at zero. -/
namespace TargetReconstruction.Rotation.Split
open Matrix Complex MeasureTheory Filter Paper Tail
open scoped Topology ComplexConjugate
noncomputable section

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {G : Points V}


private def quad (A B C D : Space → ℂ) (z : ℂ) (x : Space) :=
  A x + z * B x + conj z * C x + conj z * z * D x

private lemma polar (A B C D : Space → ℂ) (x : Space) (t : ℝ) :
    let q := quad A B C D
    q t x - q (-t) x - I * (q (I*t) x - q (-(I*t)) x) = 4 * t * B x := by
  simp only [quad,map_mul,map_neg,conj_ofReal,conj_I]
  ring_nf
  simp only [I_sq]; ring

private lemma diag (A B C D : Space → ℂ) (x : Space) (t : ℝ) :
    let q := quad A B C D
    q t x + q (-t) x + q (I*t) x + q (-(I*t)) x = 4 * (A x + t^2 * D x) := by
  simp only [quad,map_mul,map_neg,conj_ofReal,conj_I]
  ring_nf
  simp only [I_sq]; ring

private lemma opt {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : ∀ t : ℝ, 0 ≤ t → t*b ≤ a + t^2*c) : b^2 ≤ 4*a*c := by
  rcases hc.eq_or_lt with e|e
  · subst c
    rcases hb.eq_or_lt with eq|eq
    · simp [← eq]
    have u := h ((a+1)/b) (by positivity)
    rw [div_mul_cancel₀ _ eq.ne'] at u
    linarith
  have u := h (b/(2*c)) (by positivity)
  field_simp at u
  nlinarith

private lemma schwarz {A B C D : Space → ℂ} (h : ∀ z, HasRep (quad A B C D z))
    (ha : HasRep A) (hd : HasRep D) (x : Space) (hx : 0 ≤ x 3) :
    ‖B x - mass B‖^2 ≤ 4 * ‖A (ray (x 3)) - mass A‖ * ‖D (ray (x 3))‖ := by
  let q := quad A B C D
  have L (z : ℂ) := (h z).limit_bound.1
  have U (t : ℝ) :
      mass (q t) + mass (q (-t)) + mass (q (I*t)) + mass (q (-(I*t))) =
        4 * (mass A + t^2 * mass D) := by
    apply tendsto_nhds_unique ((((L t).add (L (-t))).add (L (I*t))).add (L (-(I*t))))
    simp only [diag A B C D _ t]
    exact (ha.limit_bound.1.add (hd.limit_bound.1.const_mul _)).const_mul _
  let m := mass (q 1) - mass (q (-1)) - I * (mass (q I) - mass (q (-I)))
  have lb : Tendsto (fun r => B (ray r)) atTop (𝓝 (mass B)) := by
    have hh : Tendsto (fun r => B (ray r)) atTop (𝓝 (m / 4)) := by
      refine (((((L 1).sub (L (-1))).sub (((L I).sub (L (-I))).const_mul I))).div_const 4).congr'
        (Eventually.of_forall fun r => ?_)
      have u := polar A B C D (ray r) 1
      simp only [ofReal_one,mul_one] at u
      rw [u]; ring
    rw [show mass B = _ from hh.limUnder_eq]
    exact hh
  have P (t : ℝ) :
      mass (q t) - mass (q (-t)) - I * (mass (q (I*t)) - mass (q (-(I*t)))) =
        4 * t * mass B := by
    apply tendsto_nhds_unique (((L t).sub (L (-t))).sub (((L (I*t)).sub (L (-(I*t)))).const_mul I))
    simp only [polar A B C D _ t]
    exact lb.const_mul _
  apply opt (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
  intro t ht
  let y := ray (x 3)
  let f := fun z => q z x - mass (q z)
  let g := fun z => q z y - mass (q z)
  have e : f t - f (-t) - I * (f (I*t) - f (-(I*t))) = 4 * t * (B x - mass B) := by
    dsimp [f]
    linear_combination polar A B C D x t - P t
  have u : g t + g (-t) + g (I*t) + g (-(I*t)) =
      4 * ((A y - mass A) + t^2 * (D y - mass D)) := by
    dsimp [g]
    linear_combination diag A B C D y t - U t
  have k (z : ℂ) : ‖f z‖ ≤ (g z).re := (h z).limit_bound.2.2 x hx
  have le := (norm_sub_le (f t - f (-t)) (I * (f (I*t) - f (-(I*t)))))
  rw [e,norm_mul,norm_mul,norm_mul I,norm_I,one_mul,norm_real,Real.norm_eq_abs,abs_of_nonneg ht,
    show ‖(4:ℂ)‖ = 4 by norm_num] at le
  have v := le.trans (add_le_add ((norm_sub_le _ _).trans (add_le_add (k _) (k _)))
    ((norm_sub_le _ _).trans (add_le_add (k _) (k _))))
  have ue := congrArg Complex.re u
  simp only [add_re,sub_re,← ofReal_pow, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, show (4:ℂ) = ((4:ℝ):ℂ) by norm_num] at ue
  have d : (D y).re - (mass D).re ≤ ‖D y‖ :=
    sub_le_self _ hd.limit_bound.2.1 |>.trans (re_le_norm _)
  change t * _ ≤ ‖A y - mass A‖ + t^2 * ‖D y‖
  have a := re_le_norm (A y - mass A)
  rw [sub_re] at a
  linarith [mul_le_mul_of_nonneg_left d (sq_nonneg t)]

def mixed (o : Ops V) (G : Points V) (v : Dots V) {ι : Type} (s : Finset ι)
    (w : ι → Dots V) (c : ι → ℂ) (x : Space) :=
  ∑ i ∈ s, c i * kernel o G v (w i) x

lemma mixed_bound (h : PointSpectral) (ha : RightAngles o G) (hc : EuclideanCone o G)
    (v : Dots V) (hv : Past' v) {ι : Type} (s : Finset ι) (w : ι → Dots V)
    (hw : ∀ i ∈ s, Past' (w i)) (c : ι → ℂ) (x : Space) (hx : 0 ≤ x 3) :
    ‖mixed o G v s w c x - mass (mixed o G v s w c)‖^2 ≤
      4 * ‖kernel o G v v (ray (x 3)) - mass (kernel o G v v)‖ *
        ‖cross o G s w c c (ray (x 3))‖ := by
  classical
  let C := fun y => ∑ i ∈ s, conj (c i) * kernel o G (w i) v y
  have hA : HasRep (kernel o G v v) := by
    simpa [HasRep,cross] using unordered h ha hc ({()} : Finset Unit)
      (fun _ => v) (fun _ _ => hv) (fun _ => 1)
  refine schwarz (C := C) ?_ hA (unordered h ha hc s w hw c) x hx
  intro z
  let r := insert none (s.image (some : ι → Option ι))
  let u : Option ι → Dots V := fun i => Option.elim i v w
  let b : Option ι → ℂ := fun i => Option.elim i 1 (fun i => z * c i)
  have hu : ∀ i ∈ r, Past' (u i) := by
    rintro (_|i) hi
    · exact hv
    · exact hw i (by simpa [r] using hi)
  convert unordered h ha hc r u hu b using 1
  funext y
  simp [quad, mixed, C, cross, r, u, b, Finset.sum_image (Option.some_injective _).injOn,
    Finset.mul_sum, mul_add, Finset.sum_add_distrib]
  ring_nf

end
end TargetReconstruction.Rotation.Split
