import XuGap.WardFactors

/-!
# Insertion of the differentiated measurement

In operator order the two-label coefficient is the negative of the
left-source coefficient. All unmarked labels still pass through the
original measurement, even when a shared birth is differentiated.
-/

noncomputable section
namespace XuGap.Measured

variable {I R E : Type*} [CommRing R] [AddCommGroup E] [Module R E]

theorem shuffle_zero (A : List I → E →ₗ[R] E) (l : List I) :
    shuffle A (fun _ => 0) l = 0 := by
  induction l generalizing A with
  | nil => rw [shuffle, map_zero]
  | cons i l ih => rw [shuffle, ih, ih, add_zero]

theorem shuffle_body (A : List I → E →ₗ[R] E) (x : E) (l : List I) :
    shuffle A (body x) l = A l x := by
  induction l generalizing A with
  | nil => rfl
  | cons i l ih => rw [shuffle, ih]; simp only [body, shuffle_zero, add_zero]

variable (T Y : I → E →ₗ[R] E) (b j d : I → I → R)

/-- One varied singleton, or one varied pair. -/
def variation (x : E) : List I → E
  | [] => 0
  | i :: l => Y i (body x l) + mark (j i) (body x) l

theorem variation_one (x : E) (i : I) : variation Y j x [i] = Y i x := by
  rw [variation, body, mark, add_zero]

theorem variation_two (x : E) (i k : I) :
    variation Y j x [i,k] = j i k • x := by
  rw [variation, body, map_zero, zero_add, mark, body, mark, sub_zero]

theorem variation_rest (x : E) (i k m : I) (l : List I) :
    variation Y j x (i :: k :: m :: l) = 0 := by
  rw [variation, body, map_zero, zero_add, mark, body, smul_zero]
  simp only [body, mark_const_zero, sub_zero]

/-- Moving the varied entry to the right changes the scalar pair by
its anticommutator with the unvaried entry. -/
theorem variation_step (h : ∀ i k x, Y i (T k x) = d i k • x - T k (Y i x))
    (x : E) (i : I) (l : List I) :
    shuffle (packet T b) (variation Y j x) (i :: l) =
      T i (shuffle (packet T b) (variation Y j x) l) +
      mark (b i) (shuffle (packet T b) (variation Y j x)) l +
      Y i (packet T b l x) +
      mark (fun k => j i k - d i k) (fun k => packet T b k x) l := by
  rw [shuffle]
  simp only [packet_front T b, variation, shuffle_add_left, shuffle_add_right,
    shuffle_post, shuffle_mark_left, shuffle_mark_right, shuffle_move T Y b d h,
    funext (shuffle_body (packet T b) x), mark_diff_weight]
  abel

#print axioms XuGap.Measured.shuffle_zero
#print axioms XuGap.Measured.shuffle_body
#print axioms XuGap.Measured.variation
#print axioms XuGap.Measured.variation_one
#print axioms XuGap.Measured.variation_two
#print axioms XuGap.Measured.variation_rest
#print axioms XuGap.Measured.variation_step

end XuGap.Measured
