import ChargeLimit.CubeKernel

/-! Use all ordered curvature indices. Setting the diagonal to zero
does not change contraction with an alternating field. -/
noncomputable section
open Paper Matrix
namespace ChargeLimit.Cube
variable {i j r s μ : Fin 4} {c : Bool}
variable {A B : Kernel}

def S (c : Bool) : Kernel := fun μ r s =>
  if r = s then 0 else proj c * tri μ r s

def T (c : Bool) : Kernel := fun μ r s =>
  if μ = r ∨ μ = s then -S c μ r s else S c μ r s

lemma S_off (c : Bool) (μ : Fin 4) (hrs : r ≠ s) :
    S c μ r s = proj c * (gamma r * gamma s * gamma μ) := by
  simp [S,hrs,tri]

lemma T_off (c : Bool) (μ : Fin 4) (hrs : r ≠ s) :
    T c μ r s = proj c * (gamma μ * gamma r * gamma s) := by
  rw [T,S_off c μ hrs]
  by_cases h : μ = r
  · subst μ
    rw [if_pos (Or.inl rfl),Matrix.mul_assoc (gamma r) (gamma s),skew hrs.symm,mul_neg,
      mul_neg,neg_neg,Matrix.mul_assoc (gamma r)]
  by_cases k : μ = s
  · subst μ
    rw [if_pos (Or.inr rfl),skew hrs.symm,neg_mul,mul_neg]
  rw [if_neg (not_or.mpr ⟨h,k⟩),Matrix.mul_assoc (gamma r),skew (Ne.symm k),
    mul_neg,← Matrix.mul_assoc (gamma r),skew (Ne.symm h),neg_mul,neg_neg]

theorem S_current (c : Bool) : Current c (S c) := by
  constructor
  · intro μ r s
    by_cases h : r = s
    · simp [S,h]
    simp only [S,if_neg h,if_neg (Ne.symm h),pair_swap h,mul_neg]
  · intro μ r s
    unfold S
    split
    · exact Matrix.mul_zero _
    rw [← Matrix.mul_assoc,proj_square]
  intro i j h μ r s
  simp only [S,(Equiv.swap i j).injective.eq_iff]
  split
  · simp
  rw [← Matrix.mul_assoc,turn_proj,Matrix.mul_assoc,turn_tri h.ne,
    Matrix.mul_smul,Matrix.mul_assoc]

theorem T_current (c : Bool) : Current c (T c) := by
  constructor
  · intro μ r s
    rw [T,T,(S_current c).skew μ r s]
    by_cases h : μ = s ∨ μ = r
    · rw [if_pos h,if_pos (or_comm.mp h)]
    rw [if_neg h,if_neg (fun e => h (or_comm.mp e))]
  · intro μ r s
    unfold T
    split <;> simp only [mul_neg,(S_current c).chiral]
  intro i j h μ r s
  simp only [T,(Equiv.swap i j).injective.eq_iff]
  split <;> simp only [mul_neg,(S_current c).move i j h μ r s,neg_mul,smul_neg]

end ChargeLimit.Cube
