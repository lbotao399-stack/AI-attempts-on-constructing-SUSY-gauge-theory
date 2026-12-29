import XuGap.WardPacket

/-!
# Product of two series in operator order

Each external incidence is assigned to exactly one factor. Choosing the
second factor first crosses all the odd labels still assigned to the first.
-/

noncomputable section
namespace XuGap.Measured

variable {I R E : Type*} [CommRing R] [AddCommGroup E] [Module R E]
variable (A B : List I → E →ₗ[R] E) (u v : List I → E)

/-- Left-to-right, order-preserving assignments to the two factors. -/
def shuffle (A : List I → E →ₗ[R] E) (u : List I → E) : List I → E
  | [] => A [] (u [])
  | i :: l => shuffle (fun k => A (i :: k)) u l +
      shuffle (grade A) (fun k => u (i :: k)) l

theorem shuffle_add_left (l : List I) :
    shuffle (fun k => A k + B k) u l = shuffle A u l + shuffle B u l := by
  induction l generalizing A B u with
  | nil => rfl
  | cons i l ih =>
    have e : grade (fun k => A k + B k) = fun k => grade A k + grade B k := by
      funext k
      simp only [grade_sign]
      split_ifs <;> simp [add_comm]
    rw [shuffle, shuffle, shuffle, e, ih (fun k => A (i :: k)) (fun k => B (i :: k)),
      ih (grade A) (grade B)]
    abel

theorem shuffle_sub_left (l : List I) :
    shuffle (fun k => A k - B k) u l = shuffle A u l - shuffle B u l := by
  induction l generalizing A B u with
  | nil => rfl
  | cons i l ih =>
    have e : grade (fun k => A k - B k) = fun k => grade A k - grade B k := by
      funext k
      simp only [grade_sign]
      split_ifs <;> abel
    rw [shuffle, shuffle, shuffle, e, ih (fun k => A (i :: k)) (fun k => B (i :: k)),
      ih (grade A) (grade B)]
    abel

theorem shuffle_smul_left (b : R) (l : List I) :
    shuffle (fun k => b • A k) u l = b • shuffle A u l := by
  induction l generalizing A u with
  | nil => rfl
  | cons i l ih =>
    have e : grade (fun k => b • A k) = fun k => b • grade A k := by
      funext k
      simp only [grade_sign]
      split_ifs <;> simp
    rw [shuffle, shuffle, e, ih (fun k => A (i :: k)), ih (grade A), smul_add]

theorem shuffle_neg_left (l : List I) :
    shuffle (fun k => - A k) u l = -shuffle A u l := by
  simpa only [neg_one_smul] using shuffle_smul_left A u (-1 : R) l

theorem shuffle_add_right (l : List I) :
    shuffle A (fun k => u k + v k) l = shuffle A u l + shuffle A v l := by
  induction l generalizing A u v with
  | nil => exact map_add (A []) _ _
  | cons i l ih =>
    rw [shuffle, shuffle, shuffle, ih _ u v, ih _ (fun k => u (i :: k)) (fun k => v (i :: k))]
    abel

theorem shuffle_sub_right (l : List I) :
    shuffle A (fun k => u k - v k) l = shuffle A u l - shuffle A v l := by
  induction l generalizing A u v with
  | nil => exact map_sub (A []) _ _
  | cons i l ih =>
    rw [shuffle, shuffle, shuffle, ih _ u v, ih _ (fun k => u (i :: k)) (fun k => v (i :: k))]
    abel

theorem shuffle_smul_right (b : R) (l : List I) :
    shuffle A (fun k => b • u k) l = b • shuffle A u l := by
  induction l generalizing A u with
  | nil => exact map_smul (A []) _ _
  | cons i l ih =>
    rw [shuffle, shuffle, ih _ u, ih _ (fun k => u (i :: k)), smul_add]

theorem shuffle_post (L : E →ₗ[R] E) (l : List I) :
    shuffle (fun k => L.comp (A k)) u l = L (shuffle A u l) := by
  induction l generalizing A u with
  | nil => rfl
  | cons i l ih =>
    have e : grade (fun k => L.comp (A k)) = fun k => L.comp (grade A k) := by
      funext k
      simp only [grade_sign]
      split_ifs <;> simp
    rw [shuffle, shuffle, e, ih (fun k => A (i :: k)), ih (grade A), map_add]

theorem shuffle_pre (L : E →ₗ[R] E) (l : List I) :
    shuffle (fun k => (A k).comp L) u l = shuffle A (fun k => L (u k)) l := by
  induction l generalizing A u with
  | nil => rfl
  | cons i l ih =>
    have e : grade (fun k => (A k).comp L) = fun k => (grade A k).comp L := by
      funext k
      simp only [grade_sign]
      split_ifs <;> simp
    rw [shuffle, shuffle, e, ih (fun k => A (i :: k)), ih (grade A)]

#print axioms XuGap.Measured.shuffle
#print axioms XuGap.Measured.shuffle_add_left
#print axioms XuGap.Measured.shuffle_sub_left
#print axioms XuGap.Measured.shuffle_smul_left
#print axioms XuGap.Measured.shuffle_neg_left
#print axioms XuGap.Measured.shuffle_add_right
#print axioms XuGap.Measured.shuffle_sub_right
#print axioms XuGap.Measured.shuffle_smul_right
#print axioms XuGap.Measured.shuffle_post
#print axioms XuGap.Measured.shuffle_pre

end XuGap.Measured
