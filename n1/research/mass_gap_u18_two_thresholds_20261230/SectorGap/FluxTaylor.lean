import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# The near and far contributions to the current balance

The near singularity is integrated only from a positive separation.
At large spatial distances two derivatives of the spatial current
suffice. No derivative of a coincident two-point function is used.
-/

noncomputable section
open Set
namespace SectorGap.FluxTest

/-- A quantitative mean value inequality anchored at zero. -/
theorem step_bound {f g : ℝ → ℝ} {s B : ℝ} (hs : 0 ≤ s) (z : f 0 = 0)
    (d : ∀ x ∈ Icc 0 s, HasDerivAt f (g x) x)
    (b : ∀ x ∈ Icc 0 s, |g x| ≤ B) : |f s| ≤ B * s := by
  rcases hs.eq_or_lt with he | he
  · simp [← he,z]
  obtain ⟨x,hx,e⟩ := exists_hasDerivAt_eq_slope f g he
    (fun t ht => (d t ht).continuousAt.continuousWithinAt)
    (fun t ht => d t (Ioo_subset_Icc_self ht))
  have m := b x (Ioo_subset_Icc_self hx)
  rwa [e,z,sub_zero,sub_zero,abs_div,abs_of_pos he,div_le_iff₀ he] at m

/-- F is the primitive of the far current h. Its first and second
Taylor coefficients are not bounded by the error estimate. -/
structure Far (L : ℝ) where
  F : ℝ → ℝ
  h : ℝ → ℝ
  k : ℝ → ℝ
  k' : ℝ → ℝ
  pos : 0 ≤ L
  zero : F 0 = 0
  dF : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt F (h t) t
  dh : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt h (k t) t
  dk : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt k (k' t) t
  cost : ∀ t ∈ Icc (0 : ℝ) 1, |k' t| ≤ L

namespace Far
variable {L : ℝ} (Z : Far L)

theorem first {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : |Z.k s - Z.k 0| ≤ L * s := by
  apply step_bound (f := fun t => Z.k t - Z.k 0) (g := Z.k') hs.1 (sub_self _)
  · intro t ht
    exact (Z.dk t ⟨ht.1,ht.2.trans hs.2⟩).sub_const _
  · exact fun t ht => Z.cost t ⟨ht.1,ht.2.trans hs.2⟩

theorem second {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    |Z.h s - Z.h 0 - Z.k 0 * s| ≤ L * s * s := by
  apply step_bound (f := fun t => Z.h t - Z.h 0 - Z.k 0 * t)
    (g := fun t => Z.k t - Z.k 0) hs.1 (by simp)
  · intro t ht
    have u : HasDerivAt (fun t => Z.k 0 * t) (Z.k 0) t := by
      simpa using (hasDerivAt_id' t).const_mul (Z.k 0)
    exact ((Z.dh t ⟨ht.1,ht.2.trans hs.2⟩).sub_const _).sub u
  exact fun t ht => (Z.first ⟨ht.1, ht.2.trans hs.2⟩).trans
    (mul_le_mul_of_nonneg_left ht.2 Z.pos)

theorem remainder {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    |Z.F s - Z.h 0 * s - Z.k 0 / 2 * s ^ 2| ≤ L * s ^ 3 := by
  have b : |Z.F s - Z.h 0 * s - Z.k 0 / 2 * s ^ 2| ≤ L * s * s * s := by
    apply step_bound (f := fun t => Z.F t - Z.h 0 * t - Z.k 0 / 2 * t ^ 2)
      (g := fun t => Z.h t - Z.h 0 - Z.k 0 * t) hs.1 (by simp [Z.zero])
    · intro t ht
      have u : HasDerivAt (fun t => Z.h 0 * t) (Z.h 0) t := by
        simpa using (hasDerivAt_id' t).const_mul (Z.h 0)
      have v : HasDerivAt (fun t => Z.k 0 / 2 * t ^ 2) (Z.k 0 * t) t := by
        convert (hasDerivAt_pow 2 t).const_mul (Z.k 0 / 2) using 1
        norm_num
        ring
      exact ((Z.dF t ⟨ht.1,ht.2.trans hs.2⟩).sub u).sub v
    intro t ht
    exact (Z.second ⟨ht.1,ht.2.trans hs.2⟩).trans (mul_le_mul
      (mul_le_mul_of_nonneg_left ht.2 Z.pos) ht.2 ht.1 (mul_nonneg Z.pos hs.1))
  exact b.trans_eq (by ring)

end Far

theorem decreasing {f g : ℝ → ℝ} {s : ℝ} (hs : s ≤ 1)
    (d : ∀ x ∈ Icc s 1, HasDerivAt f (g x) x)
    (b : ∀ x ∈ Icc s 1, g x ≤ 0) : f 1 ≤ f s := by
  rcases hs.eq_or_lt with e | e
  · rw [e]
  obtain ⟨x,hx,r⟩ := exists_hasDerivAt_eq_slope f g e
    (fun t ht => (d t ht).continuousAt.continuousWithinAt)
    (fun t ht => d t (Ioo_subset_Icc_self ht))
  have h := b x (Ioo_subset_Icc_self hx)
  rwa [r,div_le_iff₀ (sub_pos.mpr e),zero_mul,sub_nonpos] at h

/-- Control the near integral with the explicit barrier B / s². -/
theorem near_bound {f g : ℝ → ℝ} {s B : ℝ} (hB : 0 ≤ B) (hs : 0 < s) (h : s ≤ 1)
    (d : ∀ x ∈ Icc s 1, HasDerivAt f (g x) x)
    (b : ∀ x ∈ Icc s 1, |g x| ≤ 2 * B / x ^ 3) :
    |f s - f 1| ≤ B / s ^ 2 := by
  have db (x : ℝ) (hx : x ∈ Icc s 1) :
      HasDerivAt (fun t => B / t ^ 2) (-(2 * B / x ^ 3)) x := by
    have px := hs.trans_le hx.1
    convert (hasDerivAt_const x B).div (hasDerivAt_pow 2 x) (pow_ne_zero _ px.ne') using 1
    norm_num
    field_simp
    ring
  have lo := decreasing (f := fun x => B / x ^ 2 + f x)
    (g := fun x => -(2 * B / x ^ 3) + g x) h (fun x hx => (db x hx).add (d x hx))
    (fun x hx => by linarith only [(abs_le.mp (b x hx)).2])
  have hi := decreasing (f := fun x => B / x ^ 2 - f x)
    (g := fun x => -(2 * B / x ^ 3) - g x) h (fun x hx => (db x hx).sub (d x hx))
    (fun x hx => by linarith only [(abs_le.mp (b x hx)).1])
  simp only [one_pow,div_one] at lo hi
  rw [abs_le]
  constructor <;> linarith

end SectorGap.FluxTest

#print axioms SectorGap.FluxTest.step_bound
#print axioms SectorGap.FluxTest.Far.first
#print axioms SectorGap.FluxTest.Far.second
#print axioms SectorGap.FluxTest.Far.remainder
#print axioms SectorGap.FluxTest.decreasing
#print axioms SectorGap.FluxTest.near_bound
