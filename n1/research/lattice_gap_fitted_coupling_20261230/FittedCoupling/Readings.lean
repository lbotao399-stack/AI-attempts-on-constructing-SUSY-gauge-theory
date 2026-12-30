import FittedCoupling.Lines

/-!
# The two signed readings of a single reset

Labels can range over different types in the short and gauge sums.
In the gauge sum the input must already include the short subtraction.
The positive real denominator is the response of a unit classical action.
-/

noncomputable section

open Set

namespace FittedCoupling

/-- A fixed index set on an admissible local domain. Each label can be
tested on an admissible holomorphic path. Reflection may permute labels. -/
structure Labels (A E : Type*) [NormedAddCommGroup A] [NormedSpace ℂ A] [Star A]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [Star E] (D : Set A) where
  Index : Type
  term : Index → A → E
  cap : ℝ
  perm : Equiv.Perm Index
  budget : ∀ x ∈ D, Budget (fun i => term i x) cap
  reflect : ∀ x ∈ D, ∀ i, term (perm i) (star x) = star (term i x)
  test : ∀ i, ∀ {U : Set ℂ}, IsOpen U → ∀ {v : ℂ → A},
    DifferentiableOn ℂ v U → MapsTo v U D →
      DifferentiableOn ℂ (fun z => term i (v z)) U

variable {A E : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A] [Star A]
    [NormedAddCommGroup E] [NormedSpace ℂ E] {D : Set A}

section

variable [Star E] (L : Labels A E D)

/-- Obtain the path tests from the affine-line hypothesis in an open
chart. The budget on one-element subsets supplies the local bounds.
For a closed admissible chart, W is a neighborhood of that chart in
the chosen analytic variables, with all predicates still fixed. -/
def Labels.ofLines {W : Set A} (hw : IsOpen W) (hD : D ⊆ W)
    {I : Type} (a : I → A → E) (π : Equiv.Perm I) (M : ℝ)
    (b : ∀ x ∈ W, Budget (fun i => a i x) M)
    (hr : ∀ x ∈ D, ∀ i, a (π i) (star x) = star (a i x))
    (hl : ∀ i, LineTest (a i) W) : Labels A E D where
  Index := I
  term := a
  cap := M
  perm := π
  budget x hx := b x (hD hx)
  reflect := hr
  test i _ ho _ hd hm := by
    apply test_of_lines _ ho hd hm
    intro x hx
    refine ⟨W, hw.mem_nhds (hD hx), hl i, M, ?_⟩
    intro y hy
    simpa using (b y hy).subtotal {i}

def Labels.value (x : A) : E := ∑' i, L.term i x

theorem cap_nonneg {x : A} (hx : x ∈ D) : 0 ≤ L.cap := by
  simpa using (L.budget x hx).subtotal ∅

variable [CompleteSpace E]

theorem value_bound {x : A} (hx : x ∈ D) : ‖L.value x‖ ≤ L.cap :=
  label_bound (L.budget x hx)

theorem value_holomorphic {U : Set ℂ} (ho : IsOpen U) {v : ℂ → A}
    (hd : DifferentiableOn ℂ v U) (hm : MapsTo v U D) :
    DifferentiableOn ℂ (fun z => L.value (v z)) U :=
  label_holomorphic ho (a := fun i z => L.term i (v z))
    (fun i => L.test i ho hd hm) (fun _ hz => L.budget _ (hm hz))

end

theorem value_reflect [StarAddMonoid E] [ContinuousStar E] (L : Labels A E D)
    {x : A} (hx : x ∈ D) : L.value (star x) = star (L.value x) := by
  unfold Labels.value
  rw [← L.perm.tsum_eq (fun i => L.term i (star x)), tsum_star]
  exact tsum_congr (L.reflect x hx)

/-- The short affine Hessian and the gauge reading of the resulting
array, including the factor of inverse volume in reset (4). -/
structure Readings (A : Type*) [NormedAddCommGroup A] [NormedSpace ℂ A] [Star A]
    (D : Set A) where
  short : Labels A ℂ D
  gauge : Labels A ℂ D
  κ : ℝ
  floor : ℝ
  pos : 0 < floor
  lower : floor ≤ κ

variable (R : Readings A D)

/-- The second shift has the minus sign of the second gauge shift in the reset note. -/
def Readings.second (x : A) := -R.gauge.value x / (R.κ : ℂ)

/-- The correction subtracted from β + m in the fitted recurrence. -/
def Readings.delta (x : A) := R.short.value x - R.second x

def Readings.price : ℝ := R.short.cap + R.gauge.cap / R.floor

theorem gauge_cancel (x : A) : R.gauge.value x + R.second x * (R.κ : ℂ) = 0 := by
  have hk : (R.κ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (R.pos.trans_le R.lower).ne'
  rw [Readings.second, div_mul_cancel₀ _ hk, add_neg_cancel]

theorem reading_bound {x : A} (hx : x ∈ D) : ‖R.delta x‖ ≤ R.price := by
  have hk := R.pos.trans_le R.lower
  apply (norm_sub_le _ _).trans
  apply add_le_add (value_bound R.short hx)
  rw [Readings.second, norm_div, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hk]
  exact (div_le_div_of_nonneg_right (value_bound R.gauge hx) hk.le).trans
    (div_le_div_of_nonneg_left (cap_nonneg R.gauge hx) R.pos R.lower)

theorem reading_reflect {x : A} (hx : x ∈ D) : R.delta (star x) = star (R.delta x) := by
  simp only [Readings.delta, Readings.second, value_reflect R.short hx, value_reflect R.gauge hx,
    star_sub, star_div₀, star_neg, Complex.star_def, Complex.conj_ofReal]

theorem reading_holomorphic {U : Set ℂ} (ho : IsOpen U) {v : ℂ → A}
    (hd : DifferentiableOn ℂ v U) (hm : MapsTo v U D) :
    DifferentiableOn ℂ (fun z => R.delta (v z)) U :=
  (value_holomorphic R.short ho hd hm).sub
    ((value_holomorphic R.gauge ho hd hm).neg.div_const _)

end FittedCoupling

#print axioms FittedCoupling.cap_nonneg
#print axioms FittedCoupling.value_bound
#print axioms FittedCoupling.value_holomorphic
#print axioms FittedCoupling.value_reflect
#print axioms FittedCoupling.gauge_cancel
#print axioms FittedCoupling.reading_bound
#print axioms FittedCoupling.reading_reflect
#print axioms FittedCoupling.reading_holomorphic
