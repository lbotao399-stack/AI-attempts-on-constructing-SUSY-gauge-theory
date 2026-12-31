import ChargeLimit.PressureHops
import ChargeLimit.PressureOrthogonal
import ChargeLimit.PressureDet

/-! The normalized Hilbert-Schmidt square of the overlap is uniformly
at most 97/98 at periods at least three. -/
noncomputable section
open Paper Matrix
open scoped Matrix.Norms.L2Operator
namespace ChargeLimit.Pressure
variable {n : Type} [Fintype n] [DecidableEq n] {N : ℕ+}
open YM.CF YM.CF.Lat
variable (cut : Lattice N) (U : GaugeField N)

theorem wilson_exact (hN : 3 ≤ N.val) :
    size (wilson cut U - star (wilson cut U)) = 8 * Fintype.card (Component N) := by
  rw [← wilson_is,directed_sum]
  have hd : Fintype.card Direction = 8 := by
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
  rw [size_sum _ (fun p q _ _ => disjoint cut U hN p q)]
  simp only [directed_size,Finset.sum_const,Finset.card_univ,hd,nsmul_eq_mul,Nat.cast_ofNat]

theorem overlap_upper (hu : Paper.Regular U) (hN : 3 ≤ N.val) :
    size (overlap cut U) ≤ 97/98 * Fintype.card (Component N) := by
  have h := deficit (frame adjointHom U cut) (band adjointHom U cut (plaq_regular U hu))
  rw [wilson_is,overlap_is cut U hu,wilson_exact cut U hN] at h
  linarith

lemma dimension (N : ℕ+) : (Fintype.card (Component N) : ℝ) = 12 * (N:ℝ)^4 := by
  simp [Component,Paper.Lattice,ZMod.card]
  ring

def rate (N : ℕ+) : ℝ := 3/98 * (N:ℝ)^4

theorem overlap_loss (hu : Paper.Regular U) (hN : 3 ≤ N.val) :
    (size (overlap cut U) - Fintype.card (Component N)) / 4 ≤ -rate N := by
  have h := overlap_upper cut U hu hN
  rw [dimension] at h ⊢
  unfold rate
  linarith

theorem vacuum_decay (hu : Paper.Regular U) (hN : 3 ≤ N.val) :
    ‖gluinoIntegral cut U 0 0‖ ≤ Real.exp (-rate N) := by
  refine le_of_sq_le_sq ?_ (Real.exp_pos _).le
  rw [← norm_pow,gluino_sq cut U hu,massless,sq (Real.exp _),← Real.exp_add]
  exact (det_exp _).trans (Real.exp_le_exp.mpr (by linarith [overlap_loss cut U hu hN]))

end ChargeLimit.Pressure
