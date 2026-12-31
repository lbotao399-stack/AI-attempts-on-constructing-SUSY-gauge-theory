import Paper.Grassmann

/-! The mass below a fixed degree, and the two coefficients at
its boundary. The variable of evaluation need not equal one. -/
noncomputable section
open Paper Polynomial
namespace ChargeLimit.ScalarMass
variable {p g h : ℝ[X]} {x y z : ℝ} {q j : ℕ}

def Positive (p : ℝ[X]) := ∀ i, 0 ≤ p.coeff i

def low (p : ℝ[X]) (x : ℝ) (q : ℕ) :=
  ∑ i ∈ Finset.range q, p.coeff i * x^i

def band (p : ℝ[X]) (x : ℝ) (q : ℕ) :=
  low p x (q+2) - low p x q

lemma low_zero (p : ℝ[X]) (x : ℝ) : low p x 0 = 0 := by simp [low]

lemma low_succ (p : ℝ[X]) (x : ℝ) (q : ℕ) :
    low p x (q+1) = low p x q + p.coeff q * x^q :=
  Finset.sum_range_succ _ _

lemma band_eq (p : ℝ[X]) (x : ℝ) (q : ℕ) :
    band p x q = p.coeff q * x^q + p.coeff (q+1) * x^(q+1) := by
  rw [band,low_succ p x (q+1),low_succ]
  ring

lemma low_add (p g : ℝ[X]) (x : ℝ) (q : ℕ) :
    low (p+g) x q = low p x q + low g x q := by
  simp only [low,coeff_add,add_mul,Finset.sum_add_distrib]

lemma band_add (p g : ℝ[X]) (x : ℝ) (q : ℕ) :
    band (p+g) x q = band p x q + band g x q := by
  simp only [band,low_add]
  ring

lemma Positive.low_nonneg (h : Positive p) (hx : 0 ≤ x) (q : ℕ) :
    0 ≤ low p x q :=
  Finset.sum_nonneg fun i _ => mul_nonneg (h i) (pow_nonneg hx _)

lemma Positive.low_mono (h : Positive p) (hx : 0 ≤ x) (hj : j ≤ q) :
    low p x j ≤ low p x q :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hj)
    (fun i _ _ => mul_nonneg (h i) (pow_nonneg hx _))

lemma Positive.low_le (h : Positive p) (hx : 0 ≤ x) (q : ℕ) :
    low p x q ≤ p.eval x := by
  have eq : p.eval x = low p x (q + p.natDegree + 1) :=
    eval_eq_sum_range' (by omega) x
  rw [eq]
  exact h.low_mono hx (by omega)

lemma Positive.eval_nonneg (h : Positive p) (hx : 0 ≤ x) : 0 ≤ p.eval x :=
  (h.low_nonneg hx 0).trans (h.low_le hx _)

lemma Positive.band_nonneg (h : Positive p) (hx : 0 ≤ x) (q : ℕ) :
    0 ≤ band p x q := sub_nonneg.mpr (h.low_mono hx (by omega))

end ChargeLimit.ScalarMass
