import ChargeLimit.FreeColors
import Paper.Pfaffian

/-! Relate the determinant convention to the actual Pfaffian sum of
the article. Division by the value on the standard pairing removes
the ordering multiplicity. No invertibility assumption on the cross
matrix is required. -/
noncomputable section
open Paper Matrix
namespace ChargeLimit.Free
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def alternating (ι : Type) : ι × Bool ≃ ι ⊕ ι where
  toFun := fun (i,b) => if b then .inr i else .inl i
  invFun := Sum.elim (fun i => (i,false)) (fun i => (i,true))
  left_inv := by rintro ⟨i,_|_⟩ <;> rfl
  right_inv := by rintro (i|i) <;> rfl

def crossForm (A : Matrix ι ι ℂ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ :=
  fromBlocks 0 A (-Aᵀ) 0

omit [Fintype ι] in
theorem canonical : pairing (alternating ι) = crossForm (1 : Matrix ι ι ℂ) := by
  ext i j
  rcases i with i|i <;> rcases j with j|j <;>
    by_cases h : i = j <;> simp [pairing,alternating,crossForm,h]

def wickPf (A : Matrix ι ι ℂ) : ℂ :=
  pfaffian (alternating ι) (crossForm A) /
    pfaffian (alternating ι) (pairing (alternating ι))

theorem wickPf_eq (A : Matrix ι ι ℂ) : wickPf A = A.det := by
  let B := Matrix.fromBlocks (1 : Matrix ι ι ℂ) 0 0 A
  have hd : B.det = A.det := by simp [B,Matrix.det_fromBlocks_zero₂₁]
  have hm : Bᵀ * pairing (alternating ι) * B = crossForm A := by
    simp [B,canonical,crossForm,Matrix.fromBlocks_transpose,Matrix.fromBlocks_multiply]
  rw [wickPf,← hm,pfaffian_congr,hd,mul_div_cancel_right₀ _ (pfaffian_pairing _)]

theorem pair_pfaffian (p : Pair) :
    (∑ a : Color, ∑ b : Color, wickPf (line a b (p.1-p.2))) = pair p :=
  by simp only [wickPf_eq,pair]

theorem four_pfaffian (p : Double) (M N : Color → Color → Weyl) :
    (∑ a : Color, ∑ b : Color, ∑ c : Color, ∑ d : Color,
      wickPf (fromBlocks (line a b (p.1.1-p.1.2)) (M a d)
        (N c b) (line c d (p.2.1-p.2.2)))) = four p M N :=
  by simp only [wickPf_eq,four]

end ChargeLimit.Free
