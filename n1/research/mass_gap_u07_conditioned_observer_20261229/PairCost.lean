import PairObserver.Minor
import PairObserver.Mirror

/-! Insertion and deletion prices with the signed complete minor on the same draw. -/
noncomputable section
namespace PairObserver
open scoped BigOperators Matrix
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Matrix
open scoped Matrix.L2OpNorm
variable {ι α γ : Type} [Fintype ι] [Fintype α] [Fintype γ]
open VacuumRank
variable {K : Matrix ι ι ℂ} {U : Matrix α ι ℂ} {J : Matrix α α ℂ}
  {m : ℝ}

variable [DecidableEq α] {p : ℝ} {σ : Type} [Fintype σ]

theorem sum_frames (V : σ → Matrix α (Fin 2) ℂ)
    (f : ∑ i, V i * (V i)ᴴ = 1) (Z : Matrix α ι ℂ) :
    ∑ i, size ((V i)ᴴ * Z) = size Z := by
  unfold size
  rw [← Complex.re_sum, ← Matrix.trace_sum]
  have a (i) : trace ((V i)ᴴ * Z * ((V i)ᴴ * Z)ᴴ) =
      trace ((V i * (V i)ᴴ) * (Z * Zᴴ)) := by
    rw [conjTranspose_mul, conjTranspose_conjTranspose, ← Matrix.mul_assoc,
      trace_mul_comm _ (V i)]
    simp only [Matrix.mul_assoc]
  rw [Matrix.trace_sum]
  simp_rw [a]
  rw [← Matrix.trace_sum, ← Matrix.sum_mul, f, Matrix.one_mul]

structure Deletions (K : Matrix ι ι ℂ) (U : Matrix α ι ℂ) (J : Matrix α α ℂ)
    (p : ℝ) (d : σ → ℝ) where
  left : J * gram K U = 1
  right : gram K U * J = 1
  base : (gram K U).det = (p:ℂ)^2
  frame : σ → Matrix α (Fin 2) ℂ
  unity : ∑ i, frame i * (frame i)ᴴ = 1
  plus : ∀ i, (gram K U + frame i * (frame i)ᴴ).det = ((p:ℂ) + d i)^2
  minus : ∀ i, (gram K U - frame i * (frame i)ᴴ).det = ((p:ℂ) - d i)^2

theorem delete_price (hp : 0 < p) (d : σ → ℝ)
    (f : Deletions K U J p d)
    (r : K + Kᴴ = (2 * (m:ℂ)) • (K * Kᴴ)) :
    p * m * size (response K U J) = 2 * ∑ i, d i := by
  rw [← sum_frames f.frame f.unity, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_assoc, ← masked _ f.left r]
  exact erase _ _ _ f.right _ _ hp f.base (f.plus i) (f.minus i)

variable [DecidableEq ι] [DecidableEq γ] {W : Matrix γ ι ℂ}

structure Additions (T : Matrix ι ι ℂ) (W : Matrix γ ι ℂ)
    (p : ℝ) (w : σ → ℝ) where
  frame : σ → Matrix γ (Fin 2) ℂ
  unity : ∑ i, frame i * (frame i)ᴴ = 1
  plus : ∀ i, (p:ℂ)^2 * (1 + gram T ((frame i)ᴴ * W)).det = ((p:ℂ) + w i)^2
  minus : ∀ i, (p:ℂ)^2 * (1 - gram T ((frame i)ᴴ * W)).det = ((p:ℂ) - w i)^2

theorem append_price (hp : 0 < p) (w : σ → ℝ)
    (a : Additions (conditioned K U J) W p w)
    (h : J * gram K U = 1)
    (r : K + Kᴴ = (2 * (m:ℂ)) • (K * Kᴴ)) :
    p * m * size (W * conditioned K U J) = 2 * ∑ i, w i := by
  rw [← sum_frames a.frame a.unity, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_assoc, ← Matrix.mul_assoc, ← add_mirror _ h r]
  exact insert _ _ _ hp (a.plus i) (a.minus i)

#print axioms PairObserver.sum_frames
#print axioms PairObserver.Deletions
#print axioms PairObserver.delete_price
#print axioms PairObserver.Additions
#print axioms PairObserver.append_price

end PairObserver
end
