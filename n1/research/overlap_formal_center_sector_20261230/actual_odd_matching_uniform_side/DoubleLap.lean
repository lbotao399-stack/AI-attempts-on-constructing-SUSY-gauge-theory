import OddMinimal

/-! Taking adjoints and scalar Laplacians across a rectangular unitary
intertwiner. Each of the two commuting planes has its own tensor factor. -/
set_option autoImplicit false
noncomputable section
open YM.CF
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator Kronecker
attribute [local instance] opCStarAlgebra
namespace Actual1655.EvenFlux

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

theorem clock_intertwine_star (B : Matrix I J ℂ) (bb : B*Bᴴ = 1) (bt : Bᴴ*B = 1)
    (X : Op I) (Y : Op J) (h : X*B = B*Y) : star X * B = B * star Y := by
  have back := congrArg Matrix.conjTranspose h
  rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_mul] at back
  change Xᴴ * B = B * Yᴴ
  calc
    _ = B * (Bᴴ * Xᴴ) * B := by rw [← Matrix.mul_assoc,bb,Matrix.one_mul]
    _ = _ := by rw [back,Matrix.mul_assoc,Matrix.mul_assoc,bt,Matrix.mul_one]

theorem clock_intertwine_lap (B : Matrix I J ℂ) (bb : B*Bᴴ = 1) (bt : Bᴴ*B = 1)
    (X Y : Op I) (C D : Op J) (e : X*B = B*C) (f : Y*B = B*D) :
    planeL X Y * B = B * planeL C D := by
  simp only [planeL,Matrix.add_mul,Matrix.mul_add,Matrix.sub_mul,Matrix.mul_sub,
    Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,Matrix.mul_one,e,f,
    clock_intertwine_star B bb bt X C e,clock_intertwine_star B bb bt Y D f]

theorem plane_tensor_left (X Y : Op I) (J : Type) [Fintype J] [DecidableEq J] :
    planeL (X ⊗ₖ (1:Op J)) (Y ⊗ₖ (1:Op J)) = planeL X Y ⊗ₖ (1:Op J) := by
  simp only [planeL,op_star_kron,star_one,Matrix.add_kronecker,gap_sub_left,
    Matrix.smul_kronecker,Matrix.one_kronecker_one]

theorem plane_tensor_right (I : Type) [Fintype I] [DecidableEq I] (X Y : Op J) :
    planeL ((1:Op I) ⊗ₖ X) ((1:Op I) ⊗ₖ Y) = (1:Op I) ⊗ₖ planeL X Y := by
  simp only [planeL,op_star_kron,star_one,Matrix.kronecker_add,gap_sub_right,
    Matrix.kronecker_smul,Matrix.one_kronecker_one]

theorem double_laps {n : ℕ} (U V S T : Op I) (q : ℂ)
    (B : Matrix I (Fin (n+1) × Fin (n+1)) ℂ) (bb : B*Bᴴ = 1) (bt : Bᴴ*B = 1)
    (u : U*B = B * (clockD n q ⊗ₖ (1:Op (Fin (n+1)))))
    (v : V*B = B * (cycleS n ⊗ₖ (1:Op (Fin (n+1)))))
    (s : S*B = B * ((1:Op (Fin (n+1))) ⊗ₖ clockD n q))
    (t : T*B = B * ((1:Op (Fin (n+1))) ⊗ₖ cycleS n)) :
    let H := planeL (clockD n q) (cycleS n)
    planeL U V * B = B * (H ⊗ₖ (1:Op (Fin (n+1)))) ∧
    planeL S T * B = B * ((1:Op (Fin (n+1))) ⊗ₖ H) := by
  dsimp only
  rw [← plane_tensor_left,← plane_tensor_right]
  exact ⟨clock_intertwine_lap B bb bt _ _ _ _ u v,clock_intertwine_lap B bb bt _ _ _ _ s t⟩

#print axioms clock_intertwine_star
#print axioms clock_intertwine_lap
#print axioms plane_tensor_left
#print axioms plane_tensor_right
#print axioms double_laps
end Actual1655.EvenFlux
