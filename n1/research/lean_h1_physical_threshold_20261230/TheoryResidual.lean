import TheoryShell

/-!
# Hamiltonian residual of a unit vector in a thin shell

This bound uses the low-energy estimate on the original generator.
It is uniform over the whole normalized shell.
-/
noncomputable section
open Filter Topology Set
open scoped InnerProductSpace
namespace GoT.Physical
open GoT.Ward

variable {T : Theory}

theorem away (M : Model T) {v : T.H} {a : ℝ} (ha : 0 ≤ a) (cut : M.J.cut a v = 0) :
    ⟪(T.Ω : T.H), v⟫_ℂ = 0 := by
  have g : M.J.cut 0 (T.Ω : T.H) = T.Ω := by rw [← M.vacuum]; exact M.Z.ground
  have z := (M.J.cut_band a).hermitian (T.Ω : T.H) v
  rw [M.J.cut_ground g ha, cut, inner_zero_right] at z
  exact z

theorem residual (h : SYM T) (M : Model T) {d : ℝ} (hd : edge M < d)
    (v : T.U.smooth) (hv : ⟪(T.Ω : T.H), (v : T.H)⟫_ℂ = 0)
    (unit : ‖(v : T.H)‖ = 1) (up : M.J.cut d v = v) :
    ‖(T.U.P 0 v : T.H) - (edge M : ℂ) • (v : T.H)‖^2 ≤ d^2 - edge M ^ 2 := by
  have low : (v : T.H) ∈ T.U.low d := by
    rw [← WardProof.Goal.cut_low M.toBase d]
    exact ⟨v, up⟩
  have pos := edge_pos h M
  have small := ((Proof.LowEnergy Proof.SymbolBound T.H T.U h.spectrum d
    (pos.trans hd).le).2.2.2 0 v low).2
  rw [unit, mul_one] at small
  have large := (best_floor h M).1 v hv
  rw [unit, one_pow, mul_one] at large
  rw [norm_sub_rev, norm_sub_sq (𝕜 := ℂ), norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos pos, unit, mul_one]
  rw [inner_smul_left]
  change edge M ^ 2 - 2 * (starRingEnd ℂ (edge M : ℂ) * ⟪(v : T.H), (T.U.P 0 v : T.H)⟫_ℂ).re + ‖(T.U.P 0 v : T.H)‖ ^ 2 ≤ _
  simp only [Complex.conj_ofReal, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]
  nlinarith only [sq_le_sq' (by linarith [norm_nonneg (T.U.P 0 v : T.H)]) small,
    mul_le_mul_of_nonneg_left large pos.le]

#print axioms GoT.Physical.away
#print axioms GoT.Physical.residual
end GoT.Physical
