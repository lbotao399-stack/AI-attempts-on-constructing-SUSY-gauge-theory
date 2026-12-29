import XuGap.WardShuffle

/-! # Carrying a distinct occurrence through either factor -/

noncomputable section
namespace XuGap.Measured

variable {I R E : Type*} [CommRing R] [AddCommGroup E] [Module R E]

theorem grade_grade (u : List I → E) : grade (grade u) = u := by
  funext k
  simp only [grade_sign]
  split_ifs <;> simp

variable (A : List I → E →ₗ[R] E) (u : List I → E) (a : I → R)

theorem shuffle_mark_left (l : List I) :
    shuffle (mark a A) u l = mark a (shuffle A u) l := by
  induction l generalizing A u with
  | nil => rfl
  | cons i l ih =>
    have e : grade (mark a A) = fun k => -mark a (grade A) k := by
      funext k
      rw [mark_grade, neg_neg]
    rw [shuffle, mark, e]
    simp only [mark, shuffle, shuffle_sub_left, shuffle_smul_left, shuffle_neg_left, mark_add]
    rw [ih (fun k => A (i :: k)), ih (grade A)]
    abel

theorem shuffle_mark_right (l : List I) :
    shuffle (grade A) (mark a u) l = mark a (shuffle A u) l := by
  induction l generalizing A u with
  | nil => exact map_zero (A [])
  | cons i l ih =>
    rw [shuffle, mark, grade_grade]
    simp only [grade, mark, shuffle, shuffle_neg_left, shuffle_sub_right, shuffle_smul_right,
      mark_add]
    have h := ih (grade A) (fun k => u (i :: k))
    rw [grade_grade] at h
    rw [ih (fun k => A (i :: k)), h]
    abel

theorem mark_sum_weight (a b : I → R) (u : List I → E) (l : List I) :
    mark (fun i => a i + b i) u l = mark a u l + mark b u l := by
  induction l generalizing u with
  | nil => simp [mark]
  | cons i l ih =>
    rw [mark, mark, mark, add_smul, ih]
    abel

theorem mark_diff_weight (a b : I → R) (u : List I → E) (l : List I) :
    mark (fun i => a i - b i) u l = mark a u l - mark b u l := by
  induction l generalizing u with
  | nil => simp [mark]
  | cons i l ih =>
    rw [mark, mark, mark, sub_smul, ih]
    abel

#print axioms XuGap.Measured.grade_grade
#print axioms XuGap.Measured.shuffle_mark_left
#print axioms XuGap.Measured.shuffle_mark_right
#print axioms XuGap.Measured.mark_sum_weight
#print axioms XuGap.Measured.mark_diff_weight

end XuGap.Measured
