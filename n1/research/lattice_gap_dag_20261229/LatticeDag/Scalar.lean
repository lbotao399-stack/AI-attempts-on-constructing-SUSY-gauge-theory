import LatticeDag.Shift

/-!
# What the subtracted scalar must satisfy

The scalar `D.z` of the notes is free data. `FilledCells`, `ReflectionPositive` and `GridTranslation` are false for a wrong scalar, so each property
that they need is a visible condition here. `ScalarConditions` collects them. The exact mean value is a scalar for which the size and the
translations are no question (`meanScalar`).
The scalar `z` of `P.R` in `MassComparison` was free too. For one field the comparison fixes it up to an error that tends to 0 (`scalar_unique`), so
`final_of_leaves` takes `tiedScalar`.
-/

noncomputable section

namespace LatticeDag.BoundsSplit
open Filter Topology GoT LatticeGap Function MeasureTheory
open LatticeDag.Compact
open XuGap.ActualFiniteSU2OverlapU01

variable {tr : Trajectory}

/-- The scalar of the reflected field is the complex conjugate, in the limit of the cutoff. Without it the matrix in `ReflectionPositive` is not
hermitian (`mean_reflection_of_positive`).
Source: OA `overlap_schedule_translations_dec26.md` §4 has the identity for the averaged scalar at the planes `(k + 1/2) a₀`, exactly at each cutoff; (4) there has its invariance under
translations by `a₀`. The reflection at 0 is the reflection at `a₀ / 2` followed by the translation by `-a₀`. Both map the positions `tr.pos` to themselves modulo the period: the origin is a
site, and `a₀ / 2` lies between two sites, because `a₀ / a N` is odd in the notes. The scalar must read `f` periodically, since the translated support may cross the edge of the box. -/
def ScalarReflection (D : Notes tr) : Prop :=
  ∀ᶠ i in atTop, ∀ V ∈ D.G, ∀ (μ : Fin 4) (δ : ℝ) (f : Test), 0 < δ → Inside tr i δ [(V, f)] →
    Tendsto (fun N => D.z i N (D.θ μ V) (reflT μ f) - star (D.z i N V f)) atTop (𝓝 0)

/-- The scalar differs from the exact mean value by a bounded amount, for tests in a ball of fixed radius anywhere inside the box. Without it no bound of a word can hold. The ball may lie anywhere, because
`FilledCellsO` and `Contact` speak about words in the whole box. A lattice translation moves it to the origin, so this asks no more of the scalar of the notes than a ball at 0.
The number `r` of derivatives depends on the field only, as in `Contact`. -/
def ScalarCentred (D : Notes tr) : Prop :=
  ∀ V ∈ D.G, ∃ r : ℕ, ∀ ρ δ : ℝ, 0 < δ → ∃ C : ℝ, ∀ᶠ i in atTop, ∀ᶠ N in atTop, ∀ (c : E4) (f : Test), tsupport f ⊆ Metric.closedBall c ρ →
    Inside tr i δ [(V, f)] → (∀ j ≤ r, SchwartzMap.seminorm ℂ 0 j f ≤ 1) → ‖wordVal D.R D.z i N [(V, f)]‖ ≤ C

/-- All conditions on the scalar that the leaves about `D` need, beside linearity and the value 0 for odd labels (`Conventions`).
The averaged scalar of the notes has them only if it reads the test function periodically: a support that is moved over the edge of the box comes back on the other side. -/
structure ScalarConditions (D : Notes tr) : Prop where
  translation : ScalarTranslation D
  reflection : ScalarReflection D
  centred : ScalarCentred D

theorem expect_one' {β m : ℝ} {n : ℕ} [NeZero n] (hv : denominator (n := n) β m ≠ 0) :
    expect β m (1 : Config n → Obs n) = 1 := by
  unfold expect
  simp only [Pi.one_apply, berezin_one]
  exact div_self hv

theorem expect_centred {β m : ℝ} {n : ℕ} [NeZero n] (hv : denominator (n := n) β m ≠ 0) {A : Config n → Obs n} (hA : A ∈ Compact.Good n) (c : ℂ) :
    expect β m (A - c • (1 : Config n → Obs n)) = expect β m A - c := by
  refine (expect_sub β m hA (good_const 1) c).trans ?_
  exact congrArg _ ((congrArg (c * ·) (expect_one' hv)).trans (mul_one c))

/-- One field minus its scalar. -/
theorem wordVal_single (R : Renormalization tr) (z : ℕ → ℕ → Label → Test → ℂ) {i N : ℕ} (hv : vac tr i N ≠ 0) (V : Label) (f : Test) :
    wordVal R z i N [(V, f)] = expect (tr.β i N) (tr.m i N) (R.smear i N V f) - z i N V f := by
  have e1 : wordVal R z i N [(V, f)] = expect (tr.β i N) (tr.m i N) (R.smear i N V f - z i N V f • 1) := by
    unfold wordVal; congr 1; funext U
    simp only [wordObs, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, Pi.sub_apply, Pi.smul_apply, Pi.one_apply,
      Algebra.algebraMap_eq_smul_one]
  rw [e1]; exact expect_centred hv (good_smear R i N V f) _

/-! ## The mean value as scalar -/

/-- The exact mean value of the field, at mass 0. -/
def meanScalar (R : Renormalization (massless tr)) (i N : ℕ) (V : Label) (f : Test) : ℂ :=
  expect ((massless tr).β i N) ((massless tr).m i N) (R.smear i N V f)

/-- The same notes with the mean value as scalar. -/
def Notes.mean (D : Notes tr) : Notes tr := { D with z := meanScalar D.R }

theorem scalarCentred_mean {D : Notes tr} (hv : ∀ᶠ i in atTop, ∀ᶠ N in atTop, vac (massless tr) i N ≠ 0) : ScalarCentred D.mean := by
  intro V _
  refine ⟨0, fun ρ δ _ => ⟨0, ?_⟩⟩
  filter_upwards [hv] with i hv
  filter_upwards [hv] with N hv _ f _ _ _
  change ‖wordVal D.R (meanScalar D.R) i N [(V, f)]‖ ≤ 0
  rw [wordVal_single D.R _ hv]; simp [meanScalar]

theorem scalarTranslation_mean {D : Notes tr} (h : GridTranslation D.raw) : ScalarTranslation D.mean := by
  filter_upwards [h] with i h V hV δ q hδ
  filter_upwards [h {V} δ q (by simpa using hV) hδ] with N h f a b
  have x := h [(V, f)] (by simp) a b
  have e : ∀ g : Test, wordVal D.R 0 i N [(V, g)] = meanScalar D.R i N V g := fun g => by
    unfold wordVal meanScalar; congr 1; funext U
    simp only [wordObs, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, Pi.zero_apply, map_zero, sub_zero]
  change wordVal D.R 0 i N [(V, shiftT (gridVec D q) f)] = wordVal D.R 0 i N [(V, f)] at x
  rw [e, e] at x
  exact x

/-- **`ReflectionPositive` needs the condition.** It makes the mean value of a reflected centered field the complex conjugate. So if the raw mean values have
this symmetry, the scalars must have it too. -/
theorem mean_reflection_of_positive {D : Notes tr} (h : ReflectionPositive D) :
    ∀ᶠ i in atTop, ∀ V ∈ D.G, ∀ (μ : Fin 4) (δ : ℝ) (f : Test), 0 < δ → Inside tr i δ [(V, f)] → (∀ x ∈ tsupport f, δ ≤ x μ) →
      Tendsto (fun N => wordVal D.R D.z i N [(D.θ μ V, reflT μ f)] - star (wordVal D.R D.z i N [(V, f)])) atTop (𝓝 0) := by
  filter_upwards [h] with i h V hV μ δ f hδ hin hpos
  let w : Fin 2 → Word := ![[], [(V, f)]]
  have hw : ∀ s, (∀ p ∈ w s, p.1 ∈ D.G) ∧ Inside tr i δ (w s) ∧ (∀ p ∈ w s, ∀ x ∈ tsupport p.2, δ ≤ x μ) ∧ (w s).Pairwise (Sep δ) := by
    intro s
    fin_cases s
    · simp [w, Inside]
    · refine ⟨by simpa [w] using hV, hin, by simpa [w] using hpos, by simp [w]⟩
  have H := h μ δ hδ 2 w hw
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hη : 0 < ε / 8 := by positivity
  filter_upwards [H ![1, 0] _ hη, H ![0, 1] _ hη, H ![1, 1] _ hη, H ![1, Complex.I] _ hη] with N h1 h2 h3 h4
  simp only [Fin.sum_univ_two, w, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, star_one, star_zero, one_mul, zero_mul,
    mul_zero, mul_one, add_zero, zero_add, RCLike.star_def, map_one, map_zero, Complex.conj_I, reflW, List.map_nil, List.reverse_nil, List.nil_append,
    List.map_cons, List.reverse_cons, List.append_nil, reflM] at h1 h2 h3 h4
  have im : ∀ {x : ℂ}, (∃ t : ℝ, 0 ≤ t ∧ ‖x - t‖ ≤ ε / 8) → |x.im| ≤ ε / 8 := fun {x} ⟨t, _, h⟩ => by
    simpa using (Complex.abs_im_le_norm (x - t)).trans h
  have k1 := im h1
  have k2 := im h2
  have k3 := im h3
  have k4 := im h4
  generalize wordVal D.R D.z i N [(V, f)] = a at *
  generalize wordVal D.R D.z i N [(D.θ μ V, reflT μ f)] = b at *
  simp only [Complex.add_im, Complex.mul_im, Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im, Complex.one_re,
    Complex.one_im, neg_mul, one_mul, zero_mul, mul_one, mul_zero, add_zero, zero_add, sub_zero] at k1 k2 k3 k4
  rw [dist_zero_right]
  have e1 : (b - star a).re = b.re - a.re := by simp
  have e2 : (b - star a).im = b.im + a.im := by simp
  refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
  rw [e1, e2]
  rw [abs_le] at k1 k2 k3 k4
  have a1 : |b.im + a.im| ≤ 3 * (ε / 8) := by rw [abs_le]; constructor <;> linarith [k1.1, k1.2, k2.1, k2.2, k3.1, k3.2]
  have a2 : |b.re - a.re| ≤ 3 * (ε / 8) := by
    rw [abs_le]
    constructor <;> [skip; skip] <;> (ring_nf at k4 ⊢; linarith [k1.1, k1.2, k2.1, k2.2, k4.1, k4.2])
  linarith

/-! ## The scalar of `P.R` -/

/-- The scalar for `R` that gives each single field the same mean value as in the notes. -/
def tiedScalar (R : Renormalization tr) (D : Notes tr) (i N : ℕ) (V : Label) (f : Test) : ℂ :=
  expect (tr.β i N) (tr.m i N) (R.smear i N V f) - wordVal D.R D.z i N [(V, f)]

theorem tiedScalar_single (R : Renormalization tr) (D : Notes tr) {i N : ℕ} (hv : vac tr i N ≠ 0) (V : Label) (f : Test) :
    wordVal R (tiedScalar R D) i N [(V, f)] = wordVal D.R D.z i N [(V, f)] := by
  rw [wordVal_single R _ hv, tiedScalar, sub_sub_cancel]

/-- The comparison for a single field leaves no freedom in the scalar. -/
theorem scalar_unique {R : Renormalization tr} {D : Notes tr} {z : ℕ → ℕ → Label → Test → ℂ} (h : MassComparison R z D)
    (hv : ∀ᶠ i in atTop, ∀ᶠ N in atTop, vac tr i N ≠ 0) {V : Label} (hV : V ∈ D.G) (ρ : ℝ) :
    ∃ r : ℕ, ∀ᶠ i in atTop, ∀ η : ℝ, 0 < η → ∀ᶠ N in atTop, ∀ f : Test, UnitWord {V} 1 r 1 (Metric.closedBall 0 ρ) [(V, f)] →
      ‖z i N V f - tiedScalar R D i N V f‖ ≤ η := by
  obtain ⟨r, h⟩ := h {V} 1 ρ 1 (by simpa using hV) one_pos
  refine ⟨r, ?_⟩
  filter_upwards [h, hv] with i h hv η hη
  filter_upwards [h η hη, hv] with N h hv f hf
  have x := h _ hf
  rw [wordVal_single R z hv] at x
  rw [← norm_neg]
  convert x using 2
  unfold tiedScalar; ring

end LatticeDag.BoundsSplit
