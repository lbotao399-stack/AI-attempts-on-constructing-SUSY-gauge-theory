import WilsonCompare.Increment

/-! The Wilson sign trace is stable for a total forward error at most one half. -/

noncomputable section

open Filter Topology Set Function
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate ComplexOrder
open XuGap.ActualU1WilsonGapAlgebraU01 XuGap.ActualU1PolarityConvergenceU01
open XuGap.ActualU1MatrixSpectralU01
open XuGap.ActualFiniteSU2OverlapU01 (signCoeff)
open IndexTransport
namespace WilsonCompare

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    {H : Matrix I I ℂ} {K : Matrix J J ℂ} {U : Matrix J I ℂ}
variable {W : WilsonFrame I} {V : WilsonFrame J} {i : Fin 4}

theorem hamiltonian (g : ∀ i, V.gamma i * U = U * W.gamma i)
    (c : V.chir * U = U * W.chir) :
    ‖V.H * U - U * W.H‖ ≤ ∑ i, ‖V.T i * U - U * W.T i‖ := by
  have e : V.H0 * U - U * W.H0 = ∑ i, (V.inc i * U - U * W.inc i) := by
    rw [WilsonFrame.H0, WilsonFrame.H0, Matrix.add_mul, Matrix.mul_add,
      Matrix.sum_mul, Matrix.mul_sum, Matrix.neg_mul, Matrix.mul_neg,
      Matrix.one_mul, Matrix.mul_one,Finset.sum_sub_distrib]
    abel
  have k : star V.chir * V.chir = 1 := by rw [V.chirSA,V.chirSq]
  rw [WilsonFrame.H,WilsonFrame.H, Matrix.mul_assoc, ← Matrix.mul_assoc U,
    ← c,Matrix.mul_assoc V.chir U, ← Matrix.mul_sub,unit_rect _ _ k,e]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum (fun i _ => (inc_norm_error (g i)).le))

variable [Nonempty I] [Nonempty J]

theorem transfer_shifts (U : Matrix J I ℂ) (src : Uᴴ * U = 1) (dst : U * Uᴴ = 1)
    (a : Tight W) (b : Tight V)
    (g : ∀ i, V.gamma i * U = U * W.gamma i) (c : V.chir * U = U * W.chir)
    (d : ∑ i, ‖V.T i * U - U * W.T i‖ ≤ 1/2) :
    signIndex V.H = signIndex W.H :=
  transfer U src dst a b ((hamiltonian g c).trans d)

theorem close_shifts {V : WilsonFrame I} (a : Tight W) (b : Tight V)
    (g : ∀ i, V.gamma i = W.gamma i) (c : V.chir = W.chir)
    (d : ∑ i, ‖V.T i - W.T i‖ ≤ 1/2) :
    signIndex V.H = signIndex W.H := by
  exact transfer_shifts 1 (by simp) (by simp) a b (by simp [g]) (by simp [c]) (by simpa using d)

end WilsonCompare

#print axioms WilsonCompare.hamiltonian
#print axioms WilsonCompare.transfer_shifts
#print axioms WilsonCompare.close_shifts
