import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Positivity of a separately affine source

A nonconstant one-coordinate slice through a real positive point has a
unique zero. Conjugation fixes that zero, and the open right half-plane
condition places it on the nonpositive real axis. The phase of the slice
is therefore fixed by a single positive value.
-/
namespace Paper.Occupied
open Function
open scoped ComplexOrder

variable {ι : Type*} [DecidableEq ι]

private theorem source_cast_update (x : ι → ℝ) (i : ι) (t : ℝ) :
    (fun j => (update x i t j : ℂ)) = update (fun j => (x j : ℂ)) i (t : ℂ) := by
  funext j
  by_cases hj : j = i
  · subst j
    simp
  · simp only [update_of_ne hj]

private theorem source_update_pos (x : ι → ℝ) (hx : ∀ j, 0 < x j)
    (i : ι) {t : ℝ} (ht : 0 < t) : ∀ j, 0 < update x i t j := by
  intro j
  by_cases hj : j = i
  · subst j
    rwa [update_self]
  · rw [update_of_ne hj]
    exact hx j

private theorem source_axis_pos (F : (ι → ℂ) → ℂ)
    (ha : ∀ x i, ∃ A B : ℂ, ∀ z, F (update x i z) = A + z*B)
    (hn : ∀ x : ι → ℂ, (∀ i, 0 < (x i).re) → F x ≠ 0)
    (hs : ∀ x, F x = 0 → F (fun i => star (x i)) = 0)
    (x : ι → ℝ) (hx : ∀ i, 0 < x i) (hp : 0 < F (fun i => (x i : ℂ)))
    (i : ι) {t : ℝ} (ht : 0 < t) :
    0 < F (update (fun j => (x j : ℂ)) i (t : ℂ)) := by
  let y : ι → ℂ := fun j => (x j : ℂ)
  obtain ⟨A,B,he⟩ := ha y i
  change 0 < F (update y i (t : ℂ))
  change 0 < F y at hp
  by_cases hb : B = 0
  · have h0 := he (y i)
    rw [update_eq_self,hb,mul_zero,add_zero] at h0
    rwa [he,hb,mul_zero,add_zero,← h0]
  let r : ℂ := -A / B
  have hf (z : ℂ) : F (update y i z) = (z-r)*B := by
    rw [he,sub_mul,show r*B = -A from div_mul_cancel₀ _ hb]
    ring
  have hz : F (update y i r) = 0 := by rw [hf,sub_self,zero_mul]
  have hconj : (fun j => star (update y i r j)) = update y i (star r) := by
    funext j
    by_cases hj : j = i
    · subst j
      simp
    · rw [update_of_ne hj,update_of_ne hj]
      simp [y]
  have heq := hs _ hz
  rw [hconj,hf,mul_eq_zero] at heq
  have hstar : star r = r := sub_eq_zero.mp (heq.resolve_right hb)
  rw [Complex.star_def] at hstar
  have hr : (r.re : ℂ) = r := Complex.conj_eq_iff_re.mp hstar
  have hr0 : r.re ≤ 0 := by
    apply le_of_not_gt
    intro h
    refine hn _ (fun j => ?_) hz
    by_cases hj : j = i
    · subst j
      rwa [update_self]
    · rw [update_of_ne hj]
      exact hx j
  have hbase := hf (y i)
  rw [update_eq_self] at hbase
  change F y = ((x i : ℂ)-r)*B at hbase
  rw [← hr,← Complex.ofReal_sub] at hbase
  rw [hbase] at hp
  have hdiff : 0 < x i - r.re := sub_pos.mpr (hr0.trans_lt (hx i))
  have hB := mul_pos (Complex.zero_lt_real.mpr (inv_pos.mpr hdiff)) hp
  rw [Complex.ofReal_inv,inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr hdiff.ne')] at hB
  rw [hf,← hr,← Complex.ofReal_sub]
  exact mul_pos (Complex.zero_lt_real.mpr (sub_pos.mpr (hr0.trans_lt ht))) hB

/-- Propagate positivity at the constant half source to every positive real source. -/
theorem source_affine_pos [Fintype ι] (F : (ι → ℂ) → ℂ)
    (ha : ∀ x i, ∃ A B : ℂ, ∀ z, F (update x i z) = A + z*B)
    (hn : ∀ x : ι → ℂ, (∀ i, 0 < (x i).re) → F x ≠ 0)
    (hs : ∀ x, F x = 0 → F (fun i => star (x i)) = 0)
    (hp : 0 < F (fun _ => (1/2 : ℂ)))
    (x : ι → ℝ) (hx : ∀ i, 0 < x i) : 0 < F (fun i => (x i : ℂ)) := by
  let y (s : Finset ι) (i : ι) := if i ∈ s then x i else (1/2 : ℝ)
  have hy (s : Finset ι) (i : ι) : 0 < y s i := by
    unfold y
    split
    · exact hx i
    · norm_num
  have h (s : Finset ι) : 0 < F (fun j => (y s j : ℂ)) := by
    induction s using Finset.induction_on with
    | empty => simpa [y] using hp
    | @insert i s _ ih =>
      have e : y (insert i s) = update (y s) i (x i) := by
        funext j
        by_cases hj : j = i
        · subst j
          simp [y]
        · rw [update_of_ne hj]
          simp [y,hj]
      rw [e,source_cast_update]
      exact source_axis_pos F ha hn hs (y s) (hy s) ih i (hx i)
  simpa [y] using h Finset.univ

/-! ## Endpoints and successive differences -/

/-- An affine function on the positive real axis with nonnegative values
has a nonnegative constant term and a nonnegative slope. -/
private theorem source_axis_nonneg {A B : ℂ}
    (h : ∀ t : ℝ, 0 < t → 0 ≤ A + (t : ℂ)*B) : 0 ≤ A ∧ 0 ≤ B := by
  have hre (t : ℝ) (ht : 0 < t) : 0 ≤ A.re + t*B.re := by
    simpa only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      zero_mul,sub_zero] using (Complex.nonneg_iff.mp (h t ht)).1
  have him (t : ℝ) (ht : 0 < t) : 0 = A.im + t*B.im := by
    simpa only [Complex.add_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
      zero_mul,add_zero] using (Complex.nonneg_iff.mp (h t ht)).2
  have hB : 0 ≤ B.re := by
    apply le_of_not_gt
    intro hb
    have ht : 0 < (|A.re|+1)/(-B.re) :=
      div_pos (add_pos_of_nonneg_of_pos (abs_nonneg _) zero_lt_one) (neg_pos.mpr hb)
    have he := div_mul_cancel₀ (|A.re|+1) (neg_pos.mpr hb).ne'
    rw [mul_neg] at he
    linarith only [he,hre _ ht,le_abs_self A.re]
  have hA : 0 ≤ A.re := by
    apply le_of_not_gt
    intro ha
    have hb := add_pos_of_nonneg_of_pos hB zero_lt_one
    have ht := div_pos (neg_pos.mpr ha) hb
    have he := div_mul_cancel₀ (-A.re) hb.ne'
    linarith only [he,hre _ ht,ht]
  rw [Complex.nonneg_iff,Complex.nonneg_iff]
  exact ⟨⟨hA,by linarith only [him 1 zero_lt_one,him 2 (by norm_num)]⟩,
    ⟨hB,by linarith only [him 1 zero_lt_one,him 2 (by norm_num)]⟩⟩

private theorem source_closed_nonneg [Fintype ι] (F : (ι → ℂ) → ℂ)
    (ha : ∀ x i, ∃ A B : ℂ, ∀ z, F (update x i z) = A + z*B)
    (hp : ∀ x : ι → ℝ, (∀ i, 0 < x i) → 0 ≤ F (fun i => (x i : ℂ)))
    (x : ι → ℝ) (hx : ∀ i, 0 ≤ x i) : 0 ≤ F (fun i => (x i : ℂ)) := by
  have h (s : Finset ι) : ∀ y : ι → ℝ, (∀ j, 0 ≤ y j) →
      (∀ j, j ∉ s → 0 < y j) → 0 ≤ F (fun j => (y j : ℂ)) := by
    induction s using Finset.induction_on with
    | empty =>
      intro y _ hy
      exact hp y (fun j => hy j (Finset.notMem_empty _))
    | @insert i s _ ih =>
      intro y hy hstrict
      obtain ⟨A,B,he⟩ := ha (fun j => (y j : ℂ)) i
      have hline (t : ℝ) (ht : 0 < t) : 0 ≤ A + (t : ℂ)*B := by
        rw [← he,← source_cast_update]
        apply ih
        · intro j
          by_cases hj : j = i
          · subst j
            rw [update_self]
            exact ht.le
          · rw [update_of_ne hj]
            exact hy j
        · intro j hjs
          by_cases hj : j = i
          · subst j
            rwa [update_self]
          · rw [update_of_ne hj]
            exact hstrict j (by simp [hj,hjs])
      obtain ⟨hA,hB⟩ := source_axis_nonneg hline
      have hval := he (y i)
      rw [update_eq_self] at hval
      rw [hval]
      exact add_nonneg hA (mul_nonneg (Complex.zero_le_real.mpr (hy i)) hB)
  exact h Finset.univ x hx (by simp)

/-- A list of differences evaluates each coordinate at one and at zero.
A repeated coordinate yields the zero function. -/
def sourceDifference (F : (ι → ℂ) → ℂ) : List ι → (ι → ℂ) → ℂ
  | [] => F
  | i :: w => fun x =>
      sourceDifference F w (update x i 1) - sourceDifference F w (update x i 0)

private theorem sourceDifference_affine (F : (ι → ℂ) → ℂ)
    (ha : ∀ x i, ∃ A B : ℂ, ∀ z, F (update x i z) = A + z*B)
    (w : List ι) (x : ι → ℂ) (i : ι) : ∃ A B : ℂ, ∀ z,
      sourceDifference F w (update x i z) = A + z*B := by
  induction w generalizing x i with
  | nil => exact ha x i
  | cons j w ih =>
    by_cases hi : i = j
    · subst j
      refine ⟨sourceDifference F (i :: w) x,0,fun z => ?_⟩
      simp [sourceDifference]
    obtain ⟨A,B,h₁⟩ := ih (update x j 1) i
    obtain ⟨C,D,h₀⟩ := ih (update x j 0) i
    refine ⟨A-C,B-D,fun z => ?_⟩
    simp only [sourceDifference]
    rw [update_comm (β:=fun _ => ℂ) hi z 1 x,update_comm (β:=fun _ => ℂ) hi z 0 x,h₁,h₀]
    ring

theorem sourceDifference_nonneg [Fintype ι] (F : (ι → ℂ) → ℂ)
    (ha : ∀ x i, ∃ A B : ℂ, ∀ z, F (update x i z) = A + z*B)
    (hp : ∀ x : ι → ℝ, (∀ i, 0 < x i) → 0 ≤ F (fun i => (x i : ℂ)))
    (w : List ι) (x : ι → ℝ) (hx : ∀ i, 0 ≤ x i) :
    0 ≤ sourceDifference F w (fun j => (x j : ℂ)) := by
  induction w generalizing x with
  | nil => exact source_closed_nonneg F ha hp x hx
  | cons i w ih =>
    obtain ⟨A,B,he⟩ := sourceDifference_affine F ha w (fun j => (x j : ℂ)) i
    have hline (t : ℝ) (ht : 0 < t) : 0 ≤ A + (t : ℂ)*B := by
      rw [← he,← source_cast_update]
      apply ih
      intro j
      by_cases hj : j = i
      · subst j
        rw [update_self]
        exact ht.le
      · rw [update_of_ne hj]
        exact hx j
    simp only [sourceDifference]
    rw [he,he,one_mul,zero_mul,add_zero,add_sub_cancel_left]
    exact (source_axis_nonneg hline).2

theorem source_affine_difference [Fintype ι] (F : (ι → ℂ) → ℂ)
    (ha : ∀ x i, ∃ A B : ℂ, ∀ z, F (update x i z) = A + z*B)
    (hn : ∀ x : ι → ℂ, (∀ i, 0 < (x i).re) → F x ≠ 0)
    (hs : ∀ x, F x = 0 → F (fun i => star (x i)) = 0)
    (hp : 0 < F (fun _ => (1/2 : ℂ))) (w : List ι) :
    0 ≤ sourceDifference F w (fun _ => 0) := by
  simpa only [Complex.ofReal_zero] using sourceDifference_nonneg F ha
    (fun x hx => (source_affine_pos F ha hn hs hp x hx).le) w
    (fun _ => 0) (fun _ => le_rfl)

end Paper.Occupied
