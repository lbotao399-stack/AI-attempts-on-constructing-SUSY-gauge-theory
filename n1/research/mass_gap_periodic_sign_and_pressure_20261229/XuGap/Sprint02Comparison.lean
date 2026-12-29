import XuGap.Sprint02Regeneration

/-!
Quantitative replacement of a two-mark recursion. The expensive bilinear
norm is used once at a birth. Afterwards the mixed term travels linearly.
All estimates concern a finite initial segment of the same trajectory.
-/

noncomputable section
namespace XuGap.Sprint02
variable {G H X : ℕ → Type} {C : Type}
  [∀ n, NormedAddCommGroup (G n)] [∀ n, NormedAddCommGroup (H n)]
  [∀ n, NormedAddCommGroup (X n)] [NormedAddCommGroup C]

/-- g,h are actual singletons. g₀,h₀,y are their reference completions
and the completed mixed reference, in the actual array coordinates. -/
structure Comparison (T : Transport X C) (G H : ℕ → Type)
    [∀ n, NormedAddCommGroup (G n)] [∀ n, NormedAddCommGroup (H n)]
    (j : ℕ) (d p ε : ℝ) where
  g : ∀ n, G n
  h : ∀ n, H n
  g₀ : ∀ n, G n
  h₀ : ∀ n, H n
  y : ∀ n, X n
  S : ∀ n, G n →+ G (n+1)
  V : ∀ n, H n →+ H (n+1)
  K : ∀ n, G n →+ H n →+ X (n+1)
  hd : 1 ≤ d
  hp : 1 ≤ p
  hε : 0 ≤ ε
  init : ‖g 0 - g₀ 0‖ + ‖h 0 - h₀ 0‖ ≤ ε
  initMix : y 0 = 0
  stepG : ∀ n, n < j → g (n+1) = S n (g n)
  stepH : ∀ n, n < j → h (n+1) = V n (h n)
  linG : ∀ n, n < j → ∀ v, ‖S n v‖ ≤ d * ‖v‖
  linH : ∀ n, n < j → ∀ v, ‖V n v‖ ≤ d * ‖v‖
  linX : ∀ n, n < j → ∀ v, ‖T.A n v‖ ≤ d * ‖v‖
  bil : ∀ n, n < j → ∀ u v, ‖K n u v‖ ≤ p * ‖u‖ * ‖v‖
  growthG : ∀ n, n < j → ‖g₀ n‖ ≤ d^n
  growthH : ∀ n, n < j → ‖h n‖ ≤ d^n
  localSingle : ∀ n, n < j →
    ‖S n (g₀ n) - g₀ (n+1)‖ + ‖V n (h₀ n) - h₀ (n+1)‖ ≤ ε * d^n
  localMix : ∀ n, n < j →
    ‖T.A n (y n) + K n (g₀ n) (h₀ n) - y (n+1)‖ ≤ ε * (d^2)^n

namespace Comparison
variable {T : Transport X C} {j : ℕ} {d p ε : ℝ} (R : Comparison T G H j d p ε)

def birth (n : ℕ) := R.K n (R.g n) (R.h n)
def singleErr (n : ℕ) := ‖R.g n - R.g₀ n‖ + ‖R.h n - R.h₀ n‖

theorem single_step {n : ℕ} (hn : n < j) :
    R.singleErr (n+1) ≤ d * R.singleErr n + ε * d^n := by
  have g := norm_add_le (R.S n (R.g n - R.g₀ n)) (R.S n (R.g₀ n) - R.g₀ (n+1))
  have h := norm_add_le (R.V n (R.h n - R.h₀ n)) (R.V n (R.h₀ n) - R.h₀ (n+1))
  rw [map_sub, sub_add_sub_cancel] at g h
  unfold singleErr
  rw [R.stepG n hn, R.stepH n hn]
  have lg := R.linG n hn (R.g n - R.g₀ n)
  have lh := R.linH n hn (R.h n - R.h₀ n)
  rw [map_sub] at lg lh
  linarith only [g, h, lg, lh, R.localSingle n hn]

theorem single_bound {n : ℕ} (hn : n ≤ j) : R.singleErr n ≤ ε * (2*d)^n := by
  have hd := R.hd
  have he := R.hε
  have hd0 : 0 ≤ d := by linarith
  induction n with
  | zero => simpa [singleErr] using R.init
  | succ n ih =>
    have hx := mul_le_mul_of_nonneg_left (ih (Nat.le_of_succ_le hn)) hd0
    have hy := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hd0 (show d ≤ 2*d by linarith) n) he
    have hz := mul_le_mul_of_nonneg_right hd (show 0 ≤ ε*(2*d)^n by positivity)
    rw [pow_succ]
    linarith only [R.single_step hn, hx, hy, hz]

theorem birth_error {n : ℕ} (hn : n < j) :
    ‖R.birth n - R.K n (R.g₀ n) (R.h₀ n)‖ ≤ p * d^n * R.singleErr n := by
  have hp := R.hp
  have hp0 : 0 ≤ p := by linarith
  let a := R.g n - R.g₀ n
  let b := R.h n - R.h₀ n
  have he : R.birth n - R.K n (R.g₀ n) (R.h₀ n) =
      R.K n a (R.h n) + R.K n (R.g₀ n) b := by
    simp only [a, b, birth, map_sub, AddMonoidHom.sub_apply, sub_add_sub_cancel]
  rw [he]
  refine (norm_add_le _ _).trans ((add_le_add (R.bil n hn a (R.h n))
    (R.bil n hn (R.g₀ n) b)).trans ?_)
  have hx := mul_le_mul_of_nonneg_left (R.growthH n hn) (mul_nonneg hp0 (norm_nonneg a))
  have hy := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (R.growthG n hn) hp0) (norm_nonneg b)
  change _ ≤ p * d^n * (‖a‖ + ‖b‖)
  linarith only [hx, hy]

theorem mixed_step {n : ℕ} (hn : n < j) :
    ‖T.mixed R.birth (n+1) - R.y (n+1)‖ ≤
      d * ‖T.mixed R.birth n - R.y n‖ + p * d^n * R.singleErr n + ε * (d^2)^n := by
  let a := T.A n (T.mixed R.birth n - R.y n)
  let b := R.birth n - R.K n (R.g₀ n) (R.h₀ n)
  let c := T.A n (R.y n) + R.K n (R.g₀ n) (R.h₀ n) - R.y (n+1)
  have he : T.mixed R.birth (n+1) - R.y (n+1) = a + b + c := by
    simp only [a, b, c, Transport.mixed, map_sub]
    abel
  rw [he]
  exact (norm_add_le _ _).trans (add_le_add ((norm_add_le a b).trans
    (add_le_add (R.linX n hn _) (R.birth_error hn))) (R.localMix n hn))

theorem mixed_bound {n : ℕ} (hn : n ≤ j) :
    ‖T.mixed R.birth n - R.y n‖ ≤ p * ε * (4*d^2)^n := by
  have hd := R.hd
  have hp := R.hp
  have he := R.hε
  have hd0 : 0 ≤ d := by linarith
  have hp0 : 0 ≤ p := by linarith
  induction n with
  | zero => simp only [Transport.mixed, R.initMix, sub_zero, norm_zero]; positivity
  | succ n ih =>
    let B := 4*d^2
    have hb : d + 2 ≤ B := by unfold B; nlinarith
    have h1 := mul_le_mul_of_nonneg_left (ih (Nat.le_of_succ_le hn)) hd0
    have h2 : p * d^n * R.singleErr n ≤ p * ε * B^n := by
      calc
        _ ≤ p * d^n * (ε * (2*d)^n) :=
          mul_le_mul_of_nonneg_left (R.single_bound (Nat.le_of_succ_le hn)) (by positivity)
        _ = p * ε * (d * (2*d))^n := by rw [mul_pow]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) (by unfold B; nlinarith) n) (by positivity)
    have h3 : ε * (d^2)^n ≤ p * ε * B^n :=
      mul_le_mul (by nlinarith) (pow_le_pow_left₀ (sq_nonneg _) (by unfold B; nlinarith) _)
        (by positivity) (by positivity)
    have h4 := mul_le_mul_of_nonneg_right hb (show 0 ≤ p * ε * B^n by unfold B; positivity)
    change _ ≤ p * ε * B^(n+1)
    rw [pow_succ]
    change _ ≤ d * (p * ε * B^n) at h1
    linarith only [R.mixed_step hn, h1, h2, h3, h4]

end Comparison
end XuGap.Sprint02

#print axioms XuGap.Sprint02.Comparison.single_step
#print axioms XuGap.Sprint02.Comparison.single_bound
#print axioms XuGap.Sprint02.Comparison.birth_error
#print axioms XuGap.Sprint02.Comparison.mixed_step
#print axioms XuGap.Sprint02.Comparison.mixed_bound
