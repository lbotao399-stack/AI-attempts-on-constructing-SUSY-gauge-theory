import ChargeLimit.ChannelLower

/-! The lower charge +1 channel is one-dimensional. Imposing the opposite chirality on the gluino annihilates it. -/
noncomputable section
open Paper Matrix
namespace ChargeLimit.Channel
open Cube
variable {i j r s μ α β : Fin 4} {c : Bool} {A B : Kernel}

variable {X : Bare}

theorem wedge_lowest (c : Bool) : Lowest c (wedge c) := by
  constructor
  · intro r s
    by_cases h : r = s
    · subst s; simp [wedge]
    rw [wedge,wedge,if_neg (Ne.symm h),if_neg h,skew (Ne.symm h),Matrix.mul_neg]
  · intro r s
    unfold wedge
    split
    · rw [Matrix.mul_zero]
    rw [← Matrix.mul_assoc,proj_square]
  intro i j hij r s
  by_cases h : r = s
  · subst s; simp [wedge]
  rw [wedge,wedge,if_neg h,if_neg (fun e => h ((Equiv.swap i j).injective e)),
    ← Matrix.mul_assoc,turn_proj,Matrix.mul_assoc,← Matrix.mul_assoc (turn i j),
    turn_gamma hij.ne,Matrix.smul_mul,Matrix.mul_assoc,turn_gamma hij.ne]
  simp only [Matrix.mul_smul,smul_smul,Matrix.mul_assoc]

lemma wedge_ne (c : Bool) : wedge c ≠ 0 := by
  intro he
  have h := raise_wedge c
  rw [he] at h
  exact T_ne (!c) (h.symm.trans (by funext μ r s; simp [raise]))

lemma proj_orthogonal (c : Bool) : proj c * proj (!c) = 0 := by
  rw [proj,proj,diagonal_mul_diagonal]
  rw [show (fun i => mask c i * mask (!c) i) = 0 by
    funext i
    cases c <;> cases h : side i <;> simp [mask,h]]
  exact Matrix.diagonal_zero

theorem Lowest.wrong (h : Lowest c X) (h' : ∀ r s, X r s * proj (!c) = X r s) :
    X = 0 := by
  funext r s
  rw [← h',h.classify]
  simp only [Pi.smul_apply,Matrix.smul_mul,Pi.zero_apply,wedge]
  split
  · rw [Matrix.zero_mul,smul_zero]
  rw [Matrix.mul_assoc,← proj_even (!c),← Matrix.mul_assoc,
    proj_orthogonal,Matrix.zero_mul,smul_zero]

end ChargeLimit.Channel
