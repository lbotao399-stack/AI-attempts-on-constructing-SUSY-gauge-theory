import ExactContacts.FiniteGrid
import ExactContacts.PairRatio

/-!
# A uniform absolute error estimate on the original doubled cover
-/

noncomputable section
namespace ExactContacts.Sampling

open MeasureTheory Filter Topology XuGap.ActualFiniteSU2OverlapU01
open XuGap.OriginalMeasure LatticeGap LatticeGap.Xi ExactContacts.Marked MagneticVacuum
variable {P : Programme} {X : Xi.Auxiliary P} {i N d : ℕ} {f g F G : GoT.Test} {q ε : ℝ}

def coverPrice : ℝ := 2 * (96 * 96)

theorem cover_ge : 1 ≤ coverPrice := by norm_num [coverPrice]

theorem choice_cost (n : ℕ) [NeZero n] :
    (Fintype.card (Site (2*n)):ℝ)*3 ≤ 96^(n^4) := by
  have p : (48:ℝ) ≤ 48^(n^4) := le_self_pow₀ (by norm_num) (pow_ne_zero _ (NeZero.ne n))
  have h : ((n:ℝ)^4) ≤ 2^(n^4) := by exact_mod_cast (Nat.lt_two_pow_self (n:=n^4)).le
  rw [show (96:ℝ) = 48*2 by norm_num,mul_pow]
  apply le_trans _ (mul_le_mul p h (by positivity) (by positivity))
  simp [Site]
  exact le_of_eq (by ring)

theorem tests_late (X : Xi.Auxiliary P) (f g : GoT.Test) :
    ∀ᶠ N in atTop, ∀ x y, ‖f x*g y‖ ≤ 2^((X.size N)^4) := by
  filter_upwards [((tendsto_pow_atTop_atTop_of_one_lt
    (by norm_num : (1:ℝ) < 2)).comp (Radial.volume_tends X)).eventually
    (eventually_ge_atTop (SchwartzMap.seminorm ℂ 0 0 f * SchwartzMap.seminorm ℂ 0 0 g))]
      with N h
  intro x y
  rw [norm_mul]
  exact (mul_le_mul (SchwartzMap.norm_le_seminorm ℂ f x) (SchwartzMap.norm_le_seminorm ℂ g y)
    (norm_nonneg _) (by positivity)).trans h

theorem read_cost {R : ℝ} (w : 0 ≤ R) {A B : Point (X.size N) → Point (X.size N) → ℝ}
    (p : 0 ≤ ε) (a : ∀ x y, |A x y - B x y| ≤ ε)
    (b : ∀ x y, ‖f x*g y‖ ≤ R) :
    ‖readout X N f g A - readout X N f g B‖ ≤ R*(96*96)^((X.size N)^4)*ε := by
  apply le_trans (b:=∑ _y : Site (2*X.size N), ∑ _z : Site (2*X.size N),
    ∑ _c : Fin 3, ∑ _e : Fin 3, R*ε)
  · simp only [readout,← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ =>
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ =>
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ =>
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => ?_))))
    rw [←mul_sub,norm_mul,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul (b _ _) (a _ _) (abs_nonneg _) (by positivity)
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Fintype.card_fin,Nat.cast_ofNat]
  rw [mul_pow]
  have h := choice_cost (X.size N)
  apply le_trans _ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (mul_le_mul h h (by positivity) (by positivity)) (by positivity)) p)
  exact le_of_eq (by ring)

theorem read_error {A B : Point (X.size N) → Point (X.size N) → ℝ}
    (p : 0 ≤ ε) (a : ∀ x y, |A x y - B x y| ≤ ε)
    (b : ∀ x y, ‖f x*g y‖ ≤ 2^((X.size N)^4)) :
    ‖readout X N f g A - readout X N f g B‖ ≤ coverPrice^((X.size N)^4)*ε := by
  rw [coverPrice,mul_pow]
  exact read_cost (by positivity) p a b

end ExactContacts.Sampling
