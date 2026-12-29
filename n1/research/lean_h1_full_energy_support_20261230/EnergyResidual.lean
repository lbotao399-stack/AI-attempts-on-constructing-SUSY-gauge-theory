import TheoryResidual
import TheoryFloor

/-!
# Hamiltonian residual above an arbitrary lower cut

The quadratic expansion follows GoT.Physical.residual. The lower bound is
obtained anew from orthogonality to the entire low-energy subspace.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace
open XuGap
namespace GoT.Energy

open GoT.Ward GoT.Physical
variable {T : Theory}

theorem residual_at (h : SYM T) (M : Model T) {u d : ℝ} (hu : 0 < u) (hd : u < d)
    (v : T.U.smooth) (lo : M.J.cut u v = 0) (unit : ‖(v : T.H)‖ = 1) (up : M.J.cut d v = v) :
    ‖(T.U.P 0 v : T.H) - (u : ℂ) • (v : T.H)‖ ^ 2 ≤ d^2 - u^2 := by
  have low : (v : T.H) ∈ T.U.low d := by
    rw [← WardProof.Goal.cut_low M.toBase d]
    exact ⟨v, up⟩
  have pos := hu
  have small := ((Proof.LowEnergy Proof.SymbolBound T.H T.U h.spectrum d
    (pos.trans hd).le).2.2.2 0 v low).2
  rw [unit, mul_one] at small
  have large : u * ‖(v : T.H)‖ ^ 2 ≤ (⟪(v : T.H),(T.U.P 0 v : T.H)⟫_ℂ).re := by
    apply (Proof.EnergyDense Proof.SymbolBound T.H T.U h.spectrum).2.2.1 u hu.le v
    intro w hw
    rw [← WardProof.Goal.cut_low M.toBase u] at hw
    obtain ⟨x,rfl⟩ := hw
    change ⟪M.J.cut u x, (v : T.H)⟫_ℂ = 0
    rw [(M.J.cut_band u).hermitian,lo,inner_zero_right]
  rw [unit, one_pow, mul_one] at large
  rw [norm_sub_rev, norm_sub_sq (𝕜 := ℂ), norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos pos, unit, mul_one]
  rw [inner_smul_left]
  change u ^ 2 - 2 * (starRingEnd ℂ (u : ℂ) * ⟪(v : T.H), (T.U.P 0 v : T.H)⟫_ℂ).re + ‖(T.U.P 0 v : T.H)‖ ^ 2 ≤ _
  simp only [Complex.conj_ofReal, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]
  nlinarith only [sq_le_sq' (by linarith [norm_nonneg (T.U.P 0 v : T.H)]) small,
    mul_le_mul_of_nonneg_left large pos.le]

#print axioms GoT.Energy.residual_at
end GoT.Energy
