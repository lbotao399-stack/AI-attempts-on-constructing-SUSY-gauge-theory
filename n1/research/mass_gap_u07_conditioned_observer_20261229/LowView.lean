import PairObserver.SmoothView

/-! The true residual is confined to the original low space and its measured rows are uniformly small. -/
noncomputable section
namespace PairObserver
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Matrix
open scoped Matrix.L2OpNorm InnerProductSpace ComplexOrder
variable {ι γ : Type} [Fintype ι] [DecidableEq ι] [Fintype γ] [DecidableEq γ]
variable (H : Matrix ι ι ℂ) (W : Matrix γ ι ℂ) (a : ℝ)

omit [DecidableEq γ] in
theorem ridge_difference : residual H (reconstruct H W a) W =
    shrink (sample H W a) - H := by
  rw [residual,ridge_exact]
  abel

omit [DecidableEq γ] in
theorem ridge_real (e : Hᴴ = H) :
    (residual H (reconstruct H W a) W)ᴴ = residual H (reconstruct H W a) W := by
  rw [ridge_difference,conjTranspose_sub,shrink_real,e]

omit [DecidableEq γ] in
theorem ridge_right (hh : H*H = H) :
    residual H (reconstruct H W a) W * H = 0 := by
  rw [ridge_difference, Matrix.sub_mul, ridge_high H W a hh, hh, sub_self]

omit [DecidableEq γ] in
theorem ridge_left (hh : H*H = H) (e : Hᴴ = H) :
    H * residual H (reconstruct H W a) W = 0 := by
  have t := congrArg Matrix.conjTranspose (ridge_right H W a hh)
  rwa [conjTranspose_mul,e,ridge_real H W a e,conjTranspose_zero] at t

omit [DecidableEq γ] in
theorem residual_gain (hh : H*H = H) (e : Hᴴ = H) (ha : 0 ≤ a) :
    a*‖W * residual H (reconstruct H W a) W‖ ≤ 1/2 := by
  let A := sample H W a
  let P := residual H (reconstruct H W a) W
  have j : A * shrink A = A * P := by
    unfold P
    rw [ridge_difference,Matrix.mul_sub]
    change A * shrink A = A * shrink A - A*H
    rw [sample_low H W a hh,sub_zero]
  have b : A * P = (a:ℂ) • (W*P) := by
    have c : (1-H)*P = P := by
      rw [Matrix.sub_mul, Matrix.one_mul, ridge_left H W a hh e, sub_zero]
    rw [show A = (a:ℂ) • (W * (1-H)) from rfl,Matrix.smul_mul,Matrix.mul_assoc,c]
  have g := shrink_gain A
  rwa [j,b,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ha] at g

#print axioms PairObserver.ridge_difference
#print axioms PairObserver.ridge_real
#print axioms PairObserver.ridge_right
#print axioms PairObserver.ridge_left
#print axioms PairObserver.residual_gain

end PairObserver
end
