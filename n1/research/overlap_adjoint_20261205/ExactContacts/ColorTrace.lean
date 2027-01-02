import ExactContacts.Oriented

/-!
# Local color traces under the microscopic shifts

The trace is taken at one site and one spin. Unitary conjugation on
the right of a path cancels and conjugation by a shift on the left
translates the base point, including across the seam.
-/

noncomputable section
open scoped Matrix
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
  XuGap.ActualU1WilsonFrameU01
namespace ExactContacts
variable {n : ℕ}

def slice (x : Site n) (α : Fin 4) : Op n :=
  Matrix.diagonal fun i => if i.1 = x ∧ i.2.1 = α then 1 else 0

def colorTrace (x : Site n) (α : Fin 4) (T : Op n) : ℂ :=
  ∑ i : Fin 3, T (x,α,i) (x,α,i)

theorem colorTrace_eq (x : Site n) (α : Fin 4) (T : Op n) :
    colorTrace x α T = Matrix.trace (slice x α * T) := by
  rw [Matrix.trace, Fintype.sum_prod_type, Finset.sum_eq_single x]
  · rw [Fintype.sum_prod_type]
    simp [slice, Matrix.diagonal_mul, colorTrace]
  · intro y _ e
    simp [slice, Matrix.diagonal_mul, e]
  · simp

def colorGram (x : Site n) (α : Fin 4) (T : Op n) : ℂ :=
  colorTrace x α (T * star T)

theorem gram_neg (x : Site n) (α : Fin 4) (T : Op n) :
    colorGram x α (-T) = colorGram x α T := by
  rw [colorGram, star_neg, neg_mul_neg, colorGram]

theorem gram_right (x : Site n) (α : Fin 4) (T : Op n) {S : Op n}
    (u : S * star S = 1) : colorGram x α (T * S) = colorGram x α T := by
  rw [colorGram, star_mul, ← mul_assoc, mul_assoc T S (star S), u, mul_one, colorGram]

variable [NeZero n]

theorem slice_shift (U : Config n) (x : Site n) (α μ : Fin 4) :
    slice x α * star (shift U μ) = star (shift U μ) * slice (retreat x μ) α := by
  ext i j
  rw [slice, slice, Matrix.diagonal_mul, Matrix.mul_diagonal]
  by_cases h : star (shift U μ) i j = 0
  · rw [h, zero_mul, mul_zero]
  have e : i.1 = advance j.1 μ ∧ j.2.1 = i.2.1 := by
    by_contra f
    simp [Matrix.star_apply, shift, f] at h
  have g : i.1 = x ↔ j.1 = retreat x μ := by
    constructor
    · intro a; rw [← a, e.1, retreat_advance]
    · intro a; rw [e.1, a, advance_retreat]
  simp only [g, e.2, mul_comm]

theorem gram_retreat (U : Config n) (x : Site n) (α μ : Fin 4) (T : Op n) :
    colorGram x α (star (shift U μ) * T) = colorGram (retreat x μ) α T := by
  rw [colorGram, colorGram, star_mul, star_star, colorTrace_eq, colorTrace_eq]
  simp only [← mul_assoc]
  rw [slice_shift, Matrix.trace_mul_comm _ (shift U μ)]
  simp only [← mul_assoc, actual_shift_unitaryR, one_mul]

theorem corner_left (U : Config n) (μ ν : Fin 4) (t : Bool) :
    corner U μ ν false t =
      -(star (shift U μ) * corner U μ ν true t * star (shift U μ)) := by
  change star (shift U μ) * directed U ν t - directed U ν t * star (shift U μ) =
    -(star (shift U μ) * (shift U μ * directed U ν t - directed U ν t * shift U μ) * star (shift U μ))
  rw [mul_sub, ← mul_assoc, actual_shift_unitaryL, one_mul, sub_mul,
    ← mul_assoc (star (shift U μ)) (directed U ν t) (shift U μ),
    mul_assoc _ (shift U μ), actual_shift_unitaryR, mul_one, neg_sub]

theorem corner_right (U : Config n) (μ ν : Fin 4) (s : Bool) :
    corner U μ ν s false =
      -(star (shift U ν) * corner U μ ν s true * star (shift U ν)) := by
  change directed U μ s * star (shift U ν) - star (shift U ν) * directed U μ s =
    -(star (shift U ν) * (directed U μ s * shift U ν - shift U ν * directed U μ s) * star (shift U ν))
  rw [mul_sub, ← mul_assoc (star (shift U ν)) (shift U ν), actual_shift_unitaryL,
    one_mul, sub_mul, ← mul_assoc (star (shift U ν)) (directed U μ s) (shift U ν),
    mul_assoc _ (shift U ν), actual_shift_unitaryR, mul_one, neg_sub]

theorem left_trace (U : Config n) (x : Site n) (α μ ν : Fin 4) (t : Bool) :
    colorGram x α (corner U μ ν false t) =
      colorGram (retreat x μ) α (corner U μ ν true t) := by
  rw [corner_left, gram_neg, gram_right _ _ _ (by rw [star_star, actual_shift_unitaryL]),
    gram_retreat]

theorem right_trace (U : Config n) (x : Site n) (α μ ν : Fin 4) (s : Bool) :
    colorGram x α (corner U μ ν s false) =
      colorGram (retreat x ν) α (corner U μ ν s true) := by
  rw [corner_right, gram_neg, gram_right _ _ _ (by rw [star_star, actual_shift_unitaryL]),
    gram_retreat]

end ExactContacts
