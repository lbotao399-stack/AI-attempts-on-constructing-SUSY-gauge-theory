import PairObserver.Above

/-! Scalar native weights at one end, with independent labels at the other end. -/
noncomputable section
namespace PairObserver
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Matrix Finset
open scoped Matrix.L2OpNorm InnerProductSpace
variable {ι σ : Type} [Fintype ι] [DecidableEq ι] [Fintype σ]
variable (E : Resolution ι σ) (A : Matrix ι ι ℂ) (x y : vec ι)
variable {H : Matrix ι ι ℂ} {f : σ → ℝ}

def diagonal (E : Resolution ι σ) (f : σ → ℝ) : Matrix ι ι ℂ :=
  ∑ i, (f i : ℂ) • E.P i

theorem diagonal_right (f : σ → ℝ) (i : σ) :
    diagonal E f * E.P i = (f i:ℂ) • E.P i := by
  classical
  rw [diagonal,Matrix.sum_mul,sum_eq_single i]
  · rw [Matrix.smul_mul,E.proj]
  · intro j _ h
    rw [Matrix.smul_mul,E.apart _ _ h,smul_zero]
  simp

theorem diagonal_real (f : σ → ℝ) : (diagonal E f)ᴴ = diagonal E f := by
  simp only [diagonal,conjTranspose_sum,conjTranspose_smul,E.self,
    Complex.star_def,Complex.conj_ofReal]

theorem diagonal_comm (f : σ → ℝ) (i : σ) :
    E.P i * diagonal E f = diagonal E f * E.P i := by
  have a := congrArg Matrix.conjTranspose (diagonal_right E f i)
  rw [conjTranspose_mul,E.self,diagonal_real,conjTranspose_smul,
    E.self,show star (f i:ℂ) = f i by simp] at a
  exact a.trans (diagonal_right E f i).symm

theorem scaled_action (A : Matrix ι ι ℂ) (z : ℂ) (x : vec ι) :
    act (z • A) x = z • act A x := by
  simp [act]

theorem diagonal_vector (f : σ → ℝ) (i : σ) :
    act (diagonal E f) (act (E.P i) x) = (f i:ℂ) • act (E.P i) x := by
  rw [← compose,diagonal_right,scaled_action]

theorem entry_left (f : σ → ℝ) (i j : σ) :
    entry E (diagonal E f * A) x y i j = (f i:ℂ) * entry E A x y i j := by
  unfold entry
  rw [compose]
  have q : ⟪act (E.P i) x, act (diagonal E f) (act A (act (E.P j) y))⟫_ℂ =
      ⟪act (diagonal E f) (act (E.P i) x), act A (act (E.P j) y)⟫_ℂ := by
    rw [pull (diagonal E f),diagonal_real]
  rw [q,diagonal_vector,inner_smul_left]
  simp

theorem entry_right (f : σ → ℝ) (i j : σ) :
    entry E (A * diagonal E f) x y i j = (f j:ℂ) * entry E A x y i j := by
  unfold entry
  rw [compose,diagonal_vector]
  simp only [act,map_smul,inner_smul_right]

#print axioms PairObserver.diagonal
#print axioms PairObserver.diagonal_right
#print axioms PairObserver.diagonal_real
#print axioms PairObserver.diagonal_comm
#print axioms PairObserver.scaled_action
#print axioms PairObserver.diagonal_vector
#print axioms PairObserver.entry_left
#print axioms PairObserver.entry_right

end PairObserver
end
