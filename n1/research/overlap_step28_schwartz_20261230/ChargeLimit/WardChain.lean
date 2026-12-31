import ChargeLimit.WardPacket

/-! Chain rule for inverse affine rescaling. The temporal
component is multiplied by -1/r, the spatial ones by one. -/
noncomputable section
open Paper Filter Set MeasureTheory Complex
open scoped SchwartzMap Topology ContDiff InnerProductSpace
namespace ChargeLimit.LatticeWard
open Ordered
open Physical (partialTest)
variable {T : QuantumTheory} {L : Regulators} {k : ℕ}

lemma axis_path (y v : Points k) :
    HasDerivAt (fun t : ℝ => y + t • v) v 0 := by
  simpa only [one_smul] using! (((hasDerivAt_id' (0:ℝ)).smul_const v).const_add y)

lemma packet_path (u : Input k) (j : Fin k) (μ : Fin 4) (ε r : ℝ) (y : Points k) :
    HasDerivAt (fun t : ℝ => packet u.tests (unmove ε r (y + t • axis j μ)))
      ((jacAxis r μ:ℂ) * differentiated u j μ (unmove ε r y)) 0 := by
  let G := (fun t : ℝ => y + t • axis j μ)
  have h : HasDerivAt (fun t => unmove ε r (G t)) (undoLinear k r (axis j μ)) 0 :=
    (unmove_deriv ε r (G 0)).comp_hasDerivAt 0 (axis_path y _)
  have he := (((packet_smooth u.tests).differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt
    0 h
  rw [undo_axis,map_smul,real_smul] at he
  have h0 : G 0 = y := by simp [G]
  rw [h0] at he
  exact he

theorem derivative_probe (u : Input k) (j : Fin k) (μ : Fin 4) (m n : ℕ) (y : Points k) :
    diff (axis j μ) (u.probe m n) y =
      (jac k (u.slope m n):ℂ) * ((jacAxis (u.slope m n) μ:ℂ) *
        differentiated u j μ (unmove (node m) (u.slope m n) y)) / u.phase := by
  apply (diff_path _ _ _).unique
  exact ((packet_path u j μ (node m) (u.slope m n) y).const_mul
    (jac k (u.slope m n):ℂ)).div_const u.phase

end ChargeLimit.LatticeWard
