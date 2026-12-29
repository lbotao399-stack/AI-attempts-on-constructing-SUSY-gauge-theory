import XuGap.WardShuffleMark
import XuGap.WardPassage

/-! # Multiplication law for the singleton and pair series -/

noncomputable section
namespace XuGap.Measured

variable {I R E : Type*} [CommRing R] [AddCommGroup E] [Module R E]
variable (T S : I → E →ₗ[R] E) (b c d : I → I → R)

theorem packet_front (i : I) (l : List I) :
    packet T b (i :: l) = (T i).comp (packet T b l) + mark (b i) (packet T b) l := by
  apply LinearMap.ext
  intro x
  rw [packet_cons, LinearMap.add_apply, LinearMap.comp_apply, mark_apply]

theorem packet_move (h : ∀ i j x, S i (T j x) = d i j • x - T j (S i x))
    (i : I) (l : List I) :
    (grade (packet T b) l).comp (S i) =
      (S i).comp (packet T b l) - mark (d i) (packet T b) l := by
  apply LinearMap.ext
  intro x
  rw [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.comp_apply, mark_apply,
    packet_pass T b (d i) (S i) (h i), add_sub_cancel_left, grade_sign, grade_sign]
  split_ifs <;> rfl

/-- The left contraction crosses the first series exactly once. -/
theorem shuffle_move (h : ∀ i j x, S i (T j x) = d i j • x - T j (S i x))
    (u : List I → E) (i : I) (l : List I) :
    shuffle (grade (packet T b)) (fun k => S i (u k)) l =
      S i (shuffle (packet T b) u l) - mark (d i) (shuffle (packet T b) u) l := by
  rw [← shuffle_pre]
  simp only [packet_move T S b d h, shuffle_sub_left, shuffle_post, shuffle_mark_left]

theorem shuffle_step (h : ∀ i j x, S i (T j x) = d i j • x - T j (S i x))
    (x : E) (i : I) (l : List I) :
    shuffle (packet T b) (fun k => packet S c k x) (i :: l) =
      (T i + S i) (shuffle (packet T b) (fun k => packet S c k x) l) +
      mark (fun j => b i j + c i j - d i j) (shuffle (packet T b) (fun k => packet S c k x)) l := by
  rw [shuffle]
  simp only [packet_front T b, packet_cons S c, shuffle_add_left, shuffle_add_right,
    shuffle_post, shuffle_mark_left, shuffle_mark_right, shuffle_move T S b d h,
    mark_diff_weight, mark_sum_weight, LinearMap.add_apply]
  abel

/-- The scalar is the two original pair coefficients minus the crossed CAR
term. Neither series may be separately truncated at degree two. -/
theorem packet_product (h : ∀ i j x, S i (T j x) = d i j • x - T j (S i x))
    (x : E) (l : List I) :
    shuffle (packet T b) (fun k => packet S c k x) l =
    packet (fun i => T i + S i) (fun i j => b i j + c i j - d i j) l x := by
  induction l using (measure (@List.length I)).wf.induction with
  | h l ih =>
    cases l with
    | nil => simp only [shuffle, packet_empty]
    | cons i l =>
      rw [shuffle_step T S b c d h, packet_cons, ih l (show l.length < (i :: l).length by simp)]
      congr 1
      exact mark_local _ l fun k hk =>
        ih k (show k.length < (i :: l).length by simp; omega)

#print axioms XuGap.Measured.packet_front
#print axioms XuGap.Measured.packet_move
#print axioms XuGap.Measured.shuffle_move
#print axioms XuGap.Measured.shuffle_step
#print axioms XuGap.Measured.packet_product

end XuGap.Measured
