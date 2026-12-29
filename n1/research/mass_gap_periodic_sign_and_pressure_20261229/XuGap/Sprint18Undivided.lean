import XuGap.Sprint18FundamentalWalk
import XuGap.Sprint18AgeBudget
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
Undivided comparison on a common dominating measure. The pointwise
split optimizes over how much mass to pair, including the option of
pairing nothing. No division by either vacuum or a local density.
-/

namespace XuGap.Sprint18

open MeasureTheory Real
noncomputable section

variable {Y : Type*} [NormedAddCommGroup Y]

def splitCost (p a P A E m : ℝ) : ℝ := m * E + (p-m)*P + (a-m)*A

/-- If a claimed error bound is worse than paying both sides, discard
the match. This is also how a record with no comparison is handled. -/
def pairMass (p a P A E : ℝ) : ℝ :=
  if E ≤ P + A then min p a else 0

def price (p a P A E : ℝ) : ℝ :=
  splitCost p a P A E (pairMass p a P A E)

theorem optimal_split (p a P A E m : ℝ) (hm : 0 ≤ m) (hp : m ≤ p) (ha : m ≤ a) :
    price p a P A E ≤ splitCost p a P A E m := by
  unfold price splitCost pairMass
  split
  next h =>
    have h0 := mul_nonneg (sub_nonneg.mpr (le_min hp ha)) (sub_nonneg.mpr h)
    linarith
  next h =>
    have h0 := mul_nonneg hm (sub_nonneg.mpr (le_of_not_ge h))
    linarith

theorem unmatched (p a P A : ℝ) :
    price p a P A (P+A) = p*P + a*A := by
  unfold price splitCost
  ring

theorem matched_equal (p a N : ℝ) (h : 0 ≤ N) :
    price p a N N 0 = |p-a| * N := by
  unfold price pairMass splitCost
  rw [if_pos (add_nonneg h h)]
  rcases le_total p a with hp | ha
  · rw [min_eq_left hp, abs_of_nonpos (sub_nonpos.mpr hp)]
    ring
  · rw [min_eq_right ha, abs_of_nonneg (sub_nonneg.mpr ha)]
    ring

theorem split_identity [NormedSpace ℝ Y] (p a m : ℝ) (P A : Y) :
    p • P - a • A = m • (P-A) + (p-m) • P - (a-m) • A := by
  rw [smul_sub, sub_smul, sub_smul]
  abel

theorem price_bound [NormedSpace ℝ Y] {p a E : ℝ} {P A : Y}
    (hp : 0 ≤ p) (ha : 0 ≤ a) (he : ‖P-A‖ ≤ E) :
    ‖p • P - a • A‖ ≤ price p a ‖P‖ ‖A‖ E := by
  let m := pairMass p a ‖P‖ ‖A‖ E
  have hm : 0 ≤ m ∧ m ≤ p ∧ m ≤ a := by
    unfold m pairMass
    split
    · exact ⟨le_min hp ha, min_le_left _ _, min_le_right _ _⟩
    · exact ⟨le_rfl, hp, ha⟩
  rw [split_identity p a m]
  apply (norm_sub_le _ _).trans
  apply (add_le_add (norm_add_le _ _) le_rfl).trans
  rw [norm_smul, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg hm.1, abs_of_nonneg (sub_nonneg.mpr hm.2.1),
    abs_of_nonneg (sub_nonneg.mpr hm.2.2)]
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left he hm.1) le_rfl) le_rfl

/-- A usable local bound for a fixed smooth read, with any residual
from other inputs kept separately. k acts on the base of a closed word. -/
theorem closed_read {V : Type*} {E : V → V → Type*} {r : V}
    {G : Type*} [Group G] (T : Routes E r) (A P : Field E G)
    (k : G) (D : Chord G) (w : Walk E r r) (F : G → Y) {L b : ℝ}
    (hL : 0 ≤ L) (hlip : ∀ x y, ‖F x - F y‖ ≤ L * D.d x y)
    (hinv : ∀ x, F (k * x * k⁻¹) = F x)
    (Q : Y) (hq : ‖Q - F (word P w)‖ ≤ b) :
    ‖Q - F (word A w)‖ ≤ b + L * toll (defect T A P k D) w := by
  have ht := walk_bound T A P k D w
  rw [align_base] at ht
  have h := (hlip _ _).trans (mul_le_mul_of_nonneg_left ht hL)
  rw [hinv] at h
  exact (norm_sub_le_norm_sub_add_norm_sub Q (F (word P w)) _).trans (add_le_add hq h)

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [NormedSpace ℝ Y]

/-- Inputs can already be conditional means on the tied tag program.
Use the sum of the two norms for E on records lacking any comparison.
Only the two original integrals and the final price need be integrable. -/
theorem undivided [CompleteSpace Y] {p a : X → ℝ} {P A : X → Y} {E : X → ℝ}
    (hP : Integrable (fun x => p x • P x) μ)
    (hA : Integrable (fun x => a x • A x) μ)
    (hprice : Integrable (fun x => price (p x) (a x) ‖P x‖ ‖A x‖ (E x)) μ)
    (h : ∀ᵐ x ∂μ, 0 ≤ p x ∧ 0 ≤ a x ∧ ‖P x - A x‖ ≤ E x) :
    ‖(∫ x, p x • P x ∂μ) - ∫ x, a x • A x ∂μ‖ ≤
      ∫ x, price (p x) (a x) ‖P x‖ ‖A x‖ (E x) ∂μ := by
  rw [← integral_sub hP hA]
  exact norm_integral_le_of_norm_le hprice (h.mono fun _ hx => price_bound hx.1 hx.2.1 hx.2.2)

/-- Feed undivided birth errors, including the endpoint, through a
single actual downward recurrence. X may include the level as a tag. -/
theorem undivided_ages [CompleteSpace Y] (p a E : ℕ → X → ℝ) (P A : ℕ → X → Y)
    (B t e : ℕ → ℝ) (s m : ℕ)
    (hP : ∀ i, s ≤ i → i ≤ s+m → Integrable (fun x => p i x • P i x) μ)
    (hA : ∀ i, s ≤ i → i ≤ s+m → Integrable (fun x => a i x • A i x) μ)
    (hprice : ∀ i, s ≤ i → i ≤ s+m → Integrable
      (fun x => price (p i x) (a i x) ‖P i x‖ ‖A i x‖ (E i x)) μ)
    (h : ∀ i, s ≤ i → i ≤ s+m → ∀ᵐ x ∂μ, 0 ≤ p i x ∧ 0 ≤ a i x ∧ ‖P i x - A i x‖ ≤ E i x)
    (hlocal : ∀ i, s ≤ i → i ≤ s+m → (∫ x, price (p i x) (a i x) ‖P i x‖ ‖A i x‖ (E i x) ∂μ) ≤ exp (-t i))
    (hB : ∀ i, 0 ≤ B i) (ht : ∀ i, 8 ≤ t i)
    (hu : ∀ i, 3*t i ≤ 2*t (i+1)) (hb : ∀ i, B i ≤ exp (t i/8))
    (hend : e (s+m) ≤ ‖(∫ x, p (s+m) x • P (s+m) x ∂μ) - ∫ x, a (s+m) x • A (s+m) x ∂μ‖)
    (hstep : ∀ i, s ≤ i → i < s+m →
      e i ≤ ‖(∫ x, p i x • P i x ∂μ) - ∫ x, a i x • A i x ∂μ‖ + B i * e (i+1)) :
    e s ≤ 2 * exp (-t s) := by
  have birth (i : ℕ) (hi : s ≤ i) (hj : i ≤ s+m) :
      ‖(∫ x, p i x • P i x ∂μ) - ∫ x, a i x • A i x ∂μ‖ ≤ exp (-t i) :=
    (undivided (hP i hi hj) (hA i hi hj) (hprice i hi hj) (h i hi hj)).trans (hlocal i hi hj)
  apply le_trans _ (exp_cost B (fun i => exp (-t i)) t hB ht hu hb (fun _ => le_rfl) s m)
  apply recurrence B _ hB e s m (hend.trans (birth _ (by omega) le_rfl))
  intro i hi hj
  exact (hstep i hi hj).trans (add_le_add (birth i hi hj.le) le_rfl)

end
end XuGap.Sprint18

#print axioms XuGap.Sprint18.optimal_split
#print axioms XuGap.Sprint18.unmatched
#print axioms XuGap.Sprint18.matched_equal
#print axioms XuGap.Sprint18.split_identity
#print axioms XuGap.Sprint18.price_bound
#print axioms XuGap.Sprint18.closed_read
#print axioms XuGap.Sprint18.undivided
#print axioms XuGap.Sprint18.undivided_ages
