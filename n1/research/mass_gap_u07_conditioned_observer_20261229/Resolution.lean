import PairObserver.Volume

/-! Orthogonal resolution on the original fine space. The conditional covariance may mix all the cells. -/
noncomputable section
namespace PairObserver
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Matrix Finset
open scoped Matrix.L2OpNorm InnerProductSpace
variable {ι σ : Type} [Fintype ι] [DecidableEq ι] [Fintype σ]

structure Resolution (ι σ : Type) [Fintype ι] [DecidableEq ι] [Fintype σ] where
  P : σ → Matrix ι ι ℂ
  self : ∀ i, (P i)ᴴ = P i
  proj : ∀ i, P i * P i = P i
  apart : ∀ i j, i ≠ j → P i * P j = 0
  whole : ∑ i, P i = 1

variable (E : Resolution ι σ) (A : Matrix ι ι ℂ)

theorem pull (x y : vec ι) :
    ⟪act A x,y⟫_ℂ = ⟪x,act Aᴴ y⟫_ℂ := by
  unfold act
  rw [toEuclideanLin_conjTranspose_eq_adjoint,LinearMap.adjoint_inner_right]

theorem Resolution.resolve (v : vec ι) : ∑ i, act (E.P i) v = v := by
  have a := congrArg (fun X => act X v) E.whole
  simpa [act,Matrix.toEuclideanLin_apply] using a

theorem Resolution.pythagoras (v : vec ι) : ∑ i, ‖act (E.P i) v‖^2 = ‖v‖^2 := by
  have diag (x : vec ι) : ⟪x,x⟫_ℂ = (↑(‖x‖^2) : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K,Complex.ofReal_pow]
    rfl
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum]
  have a (i) : (↑(‖act (E.P i) v‖^2) : ℂ) = ⟪v,act (E.P i) v⟫_ℂ := by
    rw [← diag,pull,E.self,← compose,E.proj]
  simp_rw [a]
  rw [← inner_sum,E.resolve,diag]

theorem Resolution.left_size : ∑ i, size (E.P i * A) = size A := by
  simp_rw [via_basis,compose]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  exact E.pythagoras _

theorem Resolution.right_size : ∑ i, size (A * E.P i) = size A := by
  have h := E.left_size Aᴴ
  have e (i) : size (A * E.P i) = size (E.P i * Aᴴ) := by
    rw [← size_adjoint (A * _),conjTranspose_mul,E.self]
  simpa only [e,size_adjoint] using h

theorem Resolution.square :
    ∑ i, ∑ j, size (E.P i * A * E.P j) = size A := by
  simp_rw [E.right_size,E.left_size]

#print axioms PairObserver.Resolution
#print axioms PairObserver.pull
#print axioms PairObserver.Resolution.resolve
#print axioms PairObserver.Resolution.pythagoras
#print axioms PairObserver.Resolution.left_size
#print axioms PairObserver.Resolution.right_size
#print axioms PairObserver.Resolution.square

end PairObserver
end
