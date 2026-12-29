import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Tactic.Linarith

/-! Original rectangular occupied compression A and its true inverse B
in occupied/empty frames (Ends §1). Both Gram inverses are fixed
expressions of that very B, not independently supplied operators.
The original completed source complement is handled by GramCompletion. -/
noncomputable section
namespace XuGap.ActualStationaryFreeGramInverse948
open scoped Matrix Matrix.L2OpNorm
open Matrix
variable {F G:Type*} [Fintype F] [Fintype G] [DecidableEq F] [DecidableEq G]

theorem target_inverse (A:Matrix G F ℂ) (B:Matrix F G ℂ) (hAB:A*B=1) (hBA:B*A=1):
    (A*Aᴴ)*(Bᴴ*B)=1 ∧ (Bᴴ*B)*(A*Aᴴ)=1 := by
  have hBAh:Aᴴ*Bᴴ=1:=by rw [←conjTranspose_mul,hBA,conjTranspose_one]
  have hABh:Bᴴ*Aᴴ=1:=by rw [←conjTranspose_mul,hAB,conjTranspose_one]
  constructor
  · calc
      (A*Aᴴ)*(Bᴴ*B)=A*((Aᴴ*Bᴴ)*B):=by simp only [Matrix.mul_assoc]
      _=1:=by rw [hBAh,Matrix.one_mul,hAB]
  · calc
      (Bᴴ*B)*(A*Aᴴ)=Bᴴ*((B*A)*Aᴴ):=by simp only [Matrix.mul_assoc]
      _=1:=by rw [hBA,Matrix.one_mul,hABh]

theorem source_inverse (A:Matrix G F ℂ) (B:Matrix F G ℂ) (hAB:A*B=1) (hBA:B*A=1):
    (Aᴴ*A)*(B*Bᴴ)=1 ∧ (B*Bᴴ)*(Aᴴ*A)=1 := by
  have hBAh:Aᴴ*Bᴴ=1:=by rw [←conjTranspose_mul,hBA,conjTranspose_one]
  have hABh:Bᴴ*Aᴴ=1:=by rw [←conjTranspose_mul,hAB,conjTranspose_one]
  constructor
  · calc
      (Aᴴ*A)*(B*Bᴴ)=Aᴴ*((A*B)*Bᴴ):=by simp only [Matrix.mul_assoc]
      _=1:=by rw [hAB,Matrix.one_mul,hBAh]
  · calc
      (B*Bᴴ)*(Aᴴ*A)=B*((Bᴴ*Aᴴ)*A):=by simp only [Matrix.mul_assoc]
      _=1:=by rw [hABh,Matrix.one_mul,hBA]

theorem both_gram_inverse_bounds (B:Matrix F G ℂ) (C L:ℝ)
    (hB:‖B‖≤C*L) :
    ‖Bᴴ*B‖≤C^2*L^2 ∧ ‖B*Bᴴ‖≤C^2*L^2 := by
  have hN:=norm_nonneg B
  have h:‖B‖*‖B‖≤C^2*L^2:=by nlinarith
  constructor
  · rw [l2_opNorm_conjTranspose_mul_self]
    exact h
  · calc
      _≤‖B‖*‖Bᴴ‖:=l2_opNorm_mul _ _
      _=‖B‖*‖B‖:=by rw [l2_opNorm_conjTranspose]
      _≤_:=h

end XuGap.ActualStationaryFreeGramInverse948
end
#print axioms XuGap.ActualStationaryFreeGramInverse948.target_inverse
#print axioms XuGap.ActualStationaryFreeGramInverse948.source_inverse
#print axioms XuGap.ActualStationaryFreeGramInverse948.both_gram_inverse_bounds
