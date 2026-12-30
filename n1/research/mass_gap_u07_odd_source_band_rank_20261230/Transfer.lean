import ParityRank.Trace
import PairObserver.Geometry

/-! A whole-matrix high-tail bound for every output contraction before choosing it. -/
noncomputable section
namespace ParityRank
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Matrix Finset PairObserver
open scoped Matrix.L2OpNorm InnerProductSpace
variable {α ι : Type} [Fintype α] [Fintype ι]
open Module
variable [DecidableEq α] [DecidableEq ι]

theorem display (A B : Matrix α ι ℂ) (P : Matrix α α ℂ) (hp : ‖P‖ ≤ 1) :
    ‖trace (P*(A*Bᴴ))‖ ≤ hs A * hs B := by
  apply le_of_sq_le_sq _ (mul_nonneg (hs_nonneg _) (hs_nonneg _))
  rw [← Matrix.mul_assoc,mul_pow,hs_sq,hs_sq]
  exact (trace_hs _ _).trans (mul_le_mul_of_nonneg_right (size_clip _ _ hp) (size_nonneg _))

omit [DecidableEq α] in
theorem crop (H : Matrix ι ι ℂ) (A : Matrix α ι ℂ) (h : ‖H‖ ≤ 1) :
    hs (A*H) ≤ hs A := by
  classical
  exact (hs_right H A).trans (mul_le_of_le_one_right (hs_nonneg _) h)

def transfer (F G A B : Matrix α ι ℂ) (K : Matrix ι ι ℂ) (w : ℝ) :=
  (hs A * w)*hs B + hs ((F-A)*K)*hs G + hs A * hs ((G-B)*Kᴴ)

theorem high_bill (F G A B : Matrix α ι ℂ) (K H : Matrix ι ι ℂ)
    (hc : H*K=K*H) (hh : ‖H‖ ≤ 1)
    {w : ℝ} (hk : ‖H*K‖ ≤ w)
    (P : Matrix α α ℂ) (hp : ‖P‖ ≤ 1) :
    ‖trace (P*(F*H*K*Gᴴ))‖ ≤ transfer F G A B K w := by
  have e : F*H*K*Gᴴ =
      (A*(H*K))*Bᴴ + ((F-A)*K*H)*Gᴴ + (A*H)*((G-B)*Kᴴ)ᴴ := by
    rw [conjTranspose_mul,conjTranspose_conjTranspose,conjTranspose_sub,
      Matrix.mul_assoc (F-A),← hc,← Matrix.mul_assoc A,← Matrix.mul_assoc (F-A),
      Matrix.sub_mul,Matrix.sub_mul,Matrix.sub_mul,← Matrix.mul_assoc (A*H),
      Matrix.mul_sub]
    abel
  rw [e, Matrix.mul_add,Matrix.mul_add,Matrix.trace_add,Matrix.trace_add,transfer]
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
    (add_le_add ?_ ?_)) ?_)
  · exact (display _ _ P hp).trans (mul_le_mul_of_nonneg_right
      ((hs_right _ _).trans (mul_le_mul_of_nonneg_left hk (hs_nonneg _))) (hs_nonneg _))
  · exact (display _ _ P hp).trans (mul_le_mul_of_nonneg_right (crop _ _ hh) (hs_nonneg _))
  · exact (display _ _ P hp).trans (mul_le_mul_of_nonneg_right (crop _ _ hh) (hs_nonneg _))

#print axioms ParityRank.display
#print axioms ParityRank.crop
#print axioms ParityRank.transfer
#print axioms ParityRank.high_bill

end ParityRank
end
