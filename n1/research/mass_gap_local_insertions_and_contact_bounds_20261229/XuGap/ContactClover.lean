import Mathlib

/-! Torus contraction of a centered divergence against a negative face.
The inputs are the one-dimensional nonnegative symbols after the two
coordinate reflections.  The total fourfold symbol includes zero. -/
namespace XuGap.ContactClover
noncomputable section
open Finset

def q (z : ℝ) := 1 - z / 4

def kernel (w : ℝ → ℝ) (a b c d : ℝ) :=
  q a * b * (w b * (a + b) + w c * c + w d * d) / (2 * (a + b + c + d))

def err (w : ℝ → ℝ) (a b c d : ℝ) :=
  q a * b * c * (w c - w b) / (2 * (a + b + c + d))

theorem split (w : ℝ → ℝ) {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hd : 0 ≤ d) :
    kernel w a b c d = q a * (b * w b) / 2 + err w a b c d + err w a b d c := by
  unfold kernel err
  rw [show a + b + d + c = a + b + c + d by ring]
  by_cases h : a + b + c + d = 0
  · have z : b = 0 := by linarith
    simp [z]
  · field_simp
    ring

theorem antisymmetric (w : ℝ → ℝ) (a b c d : ℝ) :
    err w a c b d = -err w a b c d := by
  unfold err
  rw [show a + c + b + d = a + b + c + d by ring]
  ring

variable {ι : Type*} [Fintype ι]

theorem cancel (f : ι → ι → ℝ) (h : ∀ b c, f c b = -f b c) :
    (∑ b, ∑ c, f b c) = 0 := by
  have hzero : (∑ b, ∑ c, f b c) = -(∑ b, ∑ c, f b c) := by
    calc
      _ = ∑ b, ∑ c, f c b := sum_comm
      _ = _ := by
        simp only [← sum_neg_distrib]
        apply sum_congr rfl
        intro b _
        apply sum_congr rfl
        intro c _
        exact h b c
  linarith

def total (x : ι → ℝ) (w : ℝ → ℝ) :=
  ∑ a, ∑ b, ∑ c, ∑ d, kernel w (x a) (x b) (x c) (x d)

theorem factor (x : ι → ℝ) (w : ℝ → ℝ) (hx : ∀ i, 0 ≤ x i) :
    total x w = (Fintype.card ι : ℝ)^2 * (∑ a, q (x a)) *
      (∑ b, x b * w (x b)) / 2 := by
  unfold total
  simp_rw [show ∀ a b c d, kernel w (x a) (x b) (x c) (x d) =
    q (x a) * (x b * w (x b)) / 2 + err w (x a) (x b) (x c) (x d) +
      err w (x a) (x b) (x d) (x c) from fun a b c d =>
        split w (hx a) (hx b) (hx c) (hx d), sum_add_distrib]
  have fst (a : ι) : (∑ b, ∑ c, ∑ d, err w (x a) (x b) (x c) (x d)) = 0 := by
    apply cancel
    intro b c
    simp_rw [show ∀ d, err w (x a) (x c) (x b) (x d) =
      -err w (x a) (x b) (x c) (x d) from fun d => antisymmetric w _ _ _ (x d),
      sum_neg_distrib]
  have snd (a : ι) : (∑ b, ∑ c, ∑ d, err w (x a) (x b) (x d) (x c)) = 0 := by
    calc
      _ = ∑ b, ∑ d, ∑ c, err w (x a) (x b) (x d) (x c) := by
        apply sum_congr rfl
        intro b _
        exact sum_comm
      _ = 0 := fst a
  simp only [fst, snd, sum_const_zero, add_zero]
  simp only [sum_const, card_univ, nsmul_eq_mul, ← mul_sum, ← sum_div, ← sum_mul]
  ring

theorem quarter (x : ι → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hfirst : (∑ i, x i) = 2 * (Fintype.card ι : ℝ))
    (hsecond : (∑ i, x i ^ 2) = 6 * (Fintype.card ι : ℝ)) :
    total x q = (Fintype.card ι : ℝ)^4 / 8 ∧
    total x (fun _ => 1) = (Fintype.card ι : ℝ)^4 / 2 ∧
    total x q = total x (fun _ => 1) / 4 := by
  have hq : (∑ i, q (x i)) = (Fintype.card ι : ℝ) / 2 := by
    simp only [q, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, ← sum_div, hfirst]
    ring
  have hxq : (∑ i, x i * q (x i)) = (Fintype.card ι : ℝ) / 2 := by
    simp_rw [show ∀ u : ℝ, u * q u = u - u ^ 2 / 4 from fun u => by unfold q; ring,
      sum_sub_distrib, ← sum_div, hfirst, hsecond]
    ring
  rw [factor x q hx, factor x (fun _ => 1) hx, hq, hxq]
  simp only [mul_one, hfirst]
  constructor
  · ring
  constructor <;> ring

end
end XuGap.ContactClover

#print axioms XuGap.ContactClover.q
#print axioms XuGap.ContactClover.kernel
#print axioms XuGap.ContactClover.err
#print axioms XuGap.ContactClover.split
#print axioms XuGap.ContactClover.antisymmetric
#print axioms XuGap.ContactClover.cancel
#print axioms XuGap.ContactClover.total
#print axioms XuGap.ContactClover.factor
#print axioms XuGap.ContactClover.quarter
