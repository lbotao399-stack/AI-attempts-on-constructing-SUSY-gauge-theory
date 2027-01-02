import SeedAnnulus.FlatComplement

/-! Derive the full flat cancellation (10.13) from the chain map and the rooted gradient correction. No relation between the two extended logarithms is required. -/
namespace XuGap.SeedAnnulus
noncomputable section
open scoped BigOperators

open Matrix
open scoped Matrix
variable {I U J V B K : Type} [Fintype I] [Fintype U] [Fintype J] [Fintype V]
    [Fintype B] [Fintype K] [DecidableEq I] [DecidableEq J] [DecidableEq V]
    {P : Matrix U I ℝ} {H : Matrix I I ℝ} {R : Matrix V J ℝ} {G : Matrix J J ℝ}
    (T : Matrix I J ℝ) (d : Matrix J B ℝ) (κ : ℝ)
variable {A W : Type} [Fintype A] [Fintype W]
    (d₁ : Matrix I A ℝ) (d₀ : Matrix B W ℝ) (Q : Matrix B A ℝ) (ψ : Matrix W A ℝ)
    (Qr : Matrix B A ℝ)

def firstOrder (P : Matrix U I ℝ) (x : A → ℝ) (y : B → ℝ) : U ⊕ B → ℝ :=
  Sum.elim ((P*d₁) *ᵥ x) (Real.sqrt κ • (y-Qr *ᵥ x))

omit [Fintype V] [Fintype A] [DecidableEq J] [DecidableEq V] in
theorem fine_action (h : Inverse P H) (chain : Tᵀ*d₁ = d*Q)
    (closed : d*d₀ = 0) (root : Qr = Q+d₀*ψ) :
    (finePart T P H R)ᵀ*(P*d₁) = (R*d)*Qr := by
  have e : H*(Pᵀ*P) = 1 := h
  calc
    _ = R*Tᵀ*(H*(Pᵀ*P))*d₁ := by
      rw [finePart,transpose_mul,transpose_transpose,transpose_mul,transpose_mul,h.symm]
      simp only [Matrix.mul_assoc]
    _ = _ := by
      rw [e,Matrix.mul_one,Matrix.mul_assoc,chain,root,Matrix.mul_assoc R d,
        Matrix.mul_add d,← Matrix.mul_assoc d d₀,closed,Matrix.zero_mul,add_zero]

omit [Fintype V] [Fintype B] [DecidableEq J] [DecidableEq V] in
theorem noise_action (hk : 0 < κ) :
    Real.sqrt κ • (noisePart d κ R)ᵀ = R*d := by
  rw [noisePart,transpose_smul,transpose_mul,transpose_transpose,transpose_transpose,
    smul_smul,mul_inv_cancel₀ (Real.sqrt_pos.mpr hk).ne',one_smul]

omit [Fintype V] [DecidableEq J] [DecidableEq V] in
theorem cancellation (h : Inverse P H) (hk : 0 < κ) (chain : Tᵀ*d₁ = d*Q)
    (closed : d*d₀ = 0) (root : Qr = Q+d₀*ψ) (x : A → ℝ) (y : B → ℝ) :
    (flatM T d κ P H R)ᵀ *ᵥ firstOrder κ d₁ Qr P x y = (R*d) *ᵥ y := by
  rw [flatM,transpose_fromRows,fromCols_mulVec]
  change (finePart T P H R)ᵀ *ᵥ ((P*d₁) *ᵥ x) +
    (noisePart d κ R)ᵀ *ᵥ (Real.sqrt κ • (y - Qr *ᵥ x)) = _
  rw [mulVec_mulVec,fine_action T d d₁ d₀ Q ψ Qr h chain closed root,← mulVec_mulVec,
    mulVec_smul,← smul_mulVec,noise_action d κ hk,mulVec_sub]
  abel

end
end XuGap.SeedAnnulus
#print axioms XuGap.SeedAnnulus.firstOrder
#print axioms XuGap.SeedAnnulus.fine_action
#print axioms XuGap.SeedAnnulus.noise_action
#print axioms XuGap.SeedAnnulus.cancellation
