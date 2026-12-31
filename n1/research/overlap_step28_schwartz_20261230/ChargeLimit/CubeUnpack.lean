import ChargeLimit.CubeLabels

/-! Alternating extension from the six independent curvature pairs.
Compression and extension are two-sided inverses on projected rows. -/
noncomputable section
open Paper Matrix
namespace ChargeLimit.Cube
variable {i j r s μ : Fin 4} {c : Bool}
variable {A B : Kernel}

def liftPair (F : Pair → ℂ) (r s : Fin 4) :=
  if h : r < s then F ⟨(r,s),h⟩ else if h : s < r then -F ⟨(s,r),h⟩ else 0

lemma liftPair_lt (F : Pair → ℂ) (h : r < s) :
    liftPair F r s = F ⟨(r,s),h⟩ := by simp [liftPair,h]

lemma liftPair_opp (F : Pair → ℂ) (r s : Fin 4) :
    liftPair F s r = -liftPair F r s := by
  rcases lt_trichotomy r s with h|rfl|h
  · simp [liftPair,h,h.not_gt]
  · simp [liftPair]
  simp [liftPair,h,h.not_gt]

def unpack (c : Bool) (C : Coeff) : Kernel := fun μ r s =>
  Matrix.of fun i j => if side i = c then liftPair (fun d => C (μ,slot i) (d,j)) r s else 0

lemma unpack_idx (c : Bool) (C : Coeff) (μ r s : Fin 4) (a : Fin 2) (b : Fin 4) :
    unpack c C μ r s (idx c a) b = liftPair (fun d => C (μ,a) (d,b)) r s := by
  simp [unpack,side_idx,slot_idx]

lemma pack_unpack (c : Bool) (C : Coeff) : pack c (unpack c C) = C := by
  ext ⟨μ,a⟩ ⟨⟨⟨r,s⟩,h⟩,b⟩
  rw [pack_apply,unpack_idx,liftPair_lt _ h]

theorem unpack_rows (c : Bool) (C : Coeff) : Rows c (unpack c C) := by
  constructor
  · intro μ r
    ext i j
    simp [unpack,liftPair]
  · intro μ r s
    ext i j
    rw [unpack,unpack,of_apply,Matrix.neg_apply,of_apply,liftPair_opp _ r s]
    split <;> simp
  intro μ r s
  ext i j
  rw [proj,diagonal_mul]
  by_cases h : side i = c <;> simp [mask,unpack,h]

lemma Rows.unpack_pack (h : Rows c A) : unpack c (pack c A) = A := by
  funext μ r s
  ext i j
  by_cases hi : side i = c
  · simp only [unpack,of_apply,if_pos hi,pack_apply,idx_slot_of hi]
    rcases lt_trichotomy r s with hrs|rfl|hsr
    · rw [liftPair_lt _ hrs]
    · simp [liftPair,h.zero]
    rw [liftPair_opp,liftPair_lt _ hsr]
    exact congrArg (fun M : Mat => M i j) (h.skew μ s r).symm
  simp only [unpack,of_apply,if_neg hi,support (h.chiral _ _ _) hi]

theorem Rows.ext (h : Rows c A) (k : Rows c B) (e : pack c A = pack c B) : A = B := by
  rw [← h.unpack_pack,e,k.unpack_pack]

end ChargeLimit.Cube
