import ChargeLimit.FreeCluster
import ChargeLimit.SeparatedSD

/-! A short-distance comparison in terms of the explicit chiral
determinants. Only two limits on the signed ordered data are needed.
The normalizing coefficient may vary along the trajectory. -/
noncomputable section
open Paper Filter MeasureTheory
open scoped Topology
namespace ChargeLimit.Free
open Ordered Physical Tubes

def normPair (D : Data) (g : Test) (r z : ℝ) : ℂ :=
  (z:ℂ)^2 * D.euclideanPair (dilate r (reflect g)) (dilate r g)

def normDouble (D : Data) (g : Test) (r z t : ℝ) : ℂ :=
  (z:ℂ)^4 * D.reflectedSquare (t*r) (dilate r (reflect g)) (dilate r g)

/-- z is the multiplier taking a single physical bilinear, smeared
at scale r, to the free normalization used for the comparison. -/
structure Comparison (D : Data) (g : Test) (r z : ℕ → ℝ) : Prop where
  pos : ∀ n, 0 < r n
  scale : Tendsto r atTop (𝓝[>] 0)
  two : Tendsto (fun n => normPair D g (r n) (z n)) atTop (𝓝 (mean g))
  four : ∀ᶠ t in atTop, Tendsto (fun n => (normDouble D g (r n) (z n) t).re)
    atTop (𝓝 (doubleMean g t).re)

def normalization (r z : ℝ) := Real.log r⁻¹ / (r * z)

variable {r z : ℕ → ℝ} {D : Data} {g : Test} {A : ℝ}

lemma normalize_square {s a : ℝ} (hs : 0 < s) (ha : a ≠ 0) :
    (normalization s a)^2 * a^2 = weightLog 2 s := by
  rw [normalization,Real.log_inv,weightLog,Real.rpow_neg hs.le,Real.rpow_two]
  field_simp

lemma normalize_pair (D : Data) (g : Test) {s a : ℝ} (hs : 0 < s) (ha : a ≠ 0) :
    (normalization s a:ℂ)^2 * normPair D g s a = pairAt D g 2 s := by
  rw [normPair,pairAt,← mul_assoc,← Complex.ofReal_pow,← Complex.ofReal_pow,
    ← Complex.ofReal_mul,normalize_square hs ha]

lemma normalize_double (D : Data) (g : Test) (t : ℝ) {s a : ℝ} (hs : 0 < s) (ha : a ≠ 0) :
    (normalization s a)^4 * (normDouble D g s a t).re = (squareAt D g 2 s (t*s)).re := by
  have he : (normalization s a)^4 * a^4 = (weightLog 2 s)^2 := by
    rw [← normalize_square hs ha,mul_pow,← pow_mul,← pow_mul]
  simp only [normDouble,squareAt,← Complex.ofReal_pow,Complex.re_ofReal_mul]
  rw [← mul_assoc,he]

lemma factorized (h : Probe g) (A : ℝ) :
    Tendsto (fun t => A^4 * (doubleMean g t).re) atTop (𝓝 (‖(A:ℂ)^2 * mean g‖^2)) := by
  have ht := (Complex.continuous_re.continuousAt.tendsto.comp h.cluster).const_mul (A^4)
  rw [h.mean_eq] at ht ⊢
  simp only [Function.comp_def,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero] at ht
  have he : ‖(A:ℂ)^2 * ((∫ p, density g p):ℝ)‖^2 =
      A^4 * ((∫ p, density g p)*(∫ p, density g p)) := by
    rw [← Complex.ofReal_pow,← Complex.ofReal_mul,Complex.norm_real,Real.norm_eq_abs,sq_abs]
    ring
  rwa [he]

theorem Comparison.separated (h : Comparison D g r z) (hg : Probe g)
    (ha : A ≠ 0) (hz : Tendsto (fun n => normalization (r n) (z n)) atTop (𝓝 A)) :
    SeparatedSD D g := by
  have hne : ∀ᶠ n in atTop, z n ≠ 0 := by
    filter_upwards [hz.eventually (isOpen_ne.mem_nhds ha)] with n hn he
    apply hn
    simp [normalization,he]
  refine ⟨r,(A:ℂ)^2 * mean g,_,h.pos,h.scale,
    mul_ne_zero (pow_ne_zero _ (by exact_mod_cast ha)) hg.mean_ne,?_,?_,factorized hg A⟩
  · apply (((Complex.continuous_ofReal.continuousAt.tendsto.comp hz).pow 2).mul h.two).congr'
    filter_upwards [hne] with n hn using normalize_pair D g (h.pos n) hn
  · filter_upwards [h.four] with t ht
    apply ((hz.pow 4).mul ht).congr'
    filter_upwards [hne] with n hn using normalize_double D g t (h.pos n) hn

end ChargeLimit.Free
