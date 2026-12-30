import GroupedPaths.EndBlocks

/-! The actual projected rectangular transfer of determinant (3). Both component rows come from one inverse. The free hole column can be compared before forming the rightmost H. -/
namespace XuGap.GroupedPaths
noncomputable section
open scoped BigOperators
open scoped Matrix
open Matrix
variable {Ω F G J : Type} [Fintype F] [DecidableEq F] [Fintype G] [DecidableEq G]
    [Fintype J] [DecidableEq J] {α t δ : ℝ}

def occupiedPair (P : Matrix F F ℂ) (H : Matrix G G ℂ) : Matrix (F ⊕ G) (F ⊕ G) ℂ :=
  fromBlocks P 0 0 (1-H)

def transitionRow (AF : Matrix J F ℂ) (B : Matrix F F ℂ) (AG : Matrix J G ℂ) :
    Matrix J (F ⊕ G) ℂ := fromCols (AF*B) AG

omit [DecidableEq F] in
theorem occupied_idem (P : Matrix F F ℂ) (H : Matrix G G ℂ) (p : P*P=P) (h : H*H=H) :
    occupiedPair P H * occupiedPair P H = occupiedPair P H := by
  have z : (1-H)*(1-H) = 1-H := by
    rw [sub_mul, one_mul, mul_sub, mul_one, h, sub_self, sub_zero]
  simp [occupiedPair, Matrix.fromBlocks_multiply, p, z]

variable (P : Matrix F F ℂ) (H : Matrix G G ℂ) (AF : Matrix J F ℂ) (B : Matrix F F ℂ)
    (AG : Matrix J G ℂ) (C : Matrix (F ⊕ G) J ℂ)

omit [DecidableEq F] [DecidableEq J] in
theorem inverse_blocks (ran : occupiedPair P H * C = C)
    (left : C * (transitionRow AF B AG * occupiedPair P H) = occupiedPair P H) :
    let K := C.toRows₁
    let T := C.toRows₂
    P*K = K ∧ (1-H)*T = T ∧ K*(AF*B*P) = P ∧ K*(AG*(1-H)) = 0 ∧
    T*(AF*B*P) = 0 ∧ T*(AG*(1-H)) = 1-H := by
  let K := C.toRows₁
  let T := C.toRows₂
  have eq : fromRows K T = C := fromRows_toRows _
  have r : fromRows (P*K) ((1-H)*T) = fromRows K T := by
    rw [← eq, occupiedPair, fromBlocks_mul_fromRows] at ran
    simpa only [Matrix.zero_mul, add_zero, zero_add] using ran
  have l : fromBlocks (K*(AF*B*P)) (K*(AG*(1-H))) (T*(AF*B*P)) (T*(AG*(1-H))) =
      fromBlocks P 0 0 (1-H) := by
    rw [← eq, transitionRow, occupiedPair, fromCols_mul_fromBlocks] at left
    simpa only [Matrix.mul_zero, zero_add, add_zero, fromRows_mul_fromCols] using left
  exact ⟨congrArg toRows₁ r, congrArg toRows₂ r, congrArg toBlocks₁₁ l, congrArg toBlocks₁₂ l,
    congrArg toBlocks₂₁ l, congrArg toBlocks₂₂ l⟩

omit [DecidableEq F] [DecidableEq J] in
theorem transfer_identities (ran : occupiedPair P H * C = C)
    (left : C * (transitionRow AF B AG * occupiedPair P H) = occupiedPair P H) :
    let K := C.toRows₁
    let T := C.toRows₂
    (B*K*AF)*(B*K*AF) = B*K*AF ∧ B*K*AG*H = B*(K*AG) ∧
      -(T*AG*H) = 1-H-T*AG := by
  obtain ⟨pk,_,kf,kg,_,tg⟩ := inverse_blocks P H AF B AG C ran left
  rw [← Matrix.mul_assoc, Matrix.mul_sub, Matrix.mul_one, sub_eq_zero] at kg
  rw [← Matrix.mul_assoc, Matrix.mul_sub, Matrix.mul_one] at tg
  have k : C.toRows₁ * (AF*B) * C.toRows₁ = C.toRows₁ := by
    calc
      _ = C.toRows₁ * (AF*B) * (P*C.toRows₁) := by rw [pk]
      _ = C.toRows₁ * (AF*B*P) * C.toRows₁ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [kf, pk]
  refine ⟨?_, ?_, ?_⟩
  · calc
      _ = B * (C.toRows₁ * (AF*B) * C.toRows₁) * AF := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [k]
  · rw [Matrix.mul_assoc B, Matrix.mul_assoc B, ← kg]
  · rw [← tg]
    abel

end
end XuGap.GroupedPaths
#print axioms XuGap.GroupedPaths.occupiedPair
#print axioms XuGap.GroupedPaths.transitionRow
#print axioms XuGap.GroupedPaths.occupied_idem
#print axioms XuGap.GroupedPaths.inverse_blocks
#print axioms XuGap.GroupedPaths.transfer_identities
