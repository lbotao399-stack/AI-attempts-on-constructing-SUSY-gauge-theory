import SelectedSector.ChargeStep

/-! One level of the lower bound. The square of the original current norm is multiplied by a⁻¹ Ŝ⁻² h⁻². The step uses no inverse matrix or lower singular value. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped BigOperators ComplexConjugate
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000

variable {L : ℝ} {v u : ProbeScale} {A : Matrix (Fin 2) (Fin 2) ℂ}

theorem ProbeScale.step (hL : 3 ≤ L) (spacing : v.spacing = u.spacing/L)
    (fixed : v.gluino = u.gluino) :
    v.wave * v.curvature^2 = L*u.wave * u.curvature^2 := by
  have h : 0 < L := by linarith
  have hp := u.mesh
  have hu := u.gauge
  have hv := v.gauge
  have hf := u.fermion
  unfold ProbeScale.wave
  rw [spacing,fixed]
  field_simp
  ring

theorem transfer_price (hL : 3 ≤ L) (spacing : v.spacing = u.spacing/L)
    (fixed : v.gluino = u.gluino) (gauge : 2*v.curvature ≤ 3*u.curvature)
    (hs : L^7*matrixSize A ≤ 4) :
    u.wave * (L^8*matrixSize A) ≤ L^2 * v.wave := by
  have h : 0 < L := by linarith
  have hw := u.positive.1
  have hu := u.gauge
  have hv := v.gauge
  have c := pow_le_pow_left₀ (by positivity : 0 ≤ 2*v.curvature) gauge 2
  have h2 : (9:ℝ) ≤ L^2 := by nlinarith
  apply le_of_mul_le_mul_right _ (show 0 < v.curvature^2 by positivity)
  rw [mul_assoc (L^2),ProbeScale.step hL spacing fixed]
  have e := mul_le_mul_of_nonneg_left hs (show 0 ≤ u.wave * L * v.curvature^2 by positivity)
  have f := mul_le_mul_of_nonneg_left c (mul_pos hw h).le
  have g := mul_le_mul_of_nonneg_right h2 (show 0 ≤ L*u.wave*u.curvature^2 by positivity)
  linarith only [e,f,g]

theorem transfer_lower (hL : 3 ≤ L) (spacing : v.spacing = u.spacing/L)
    (fixed : v.gluino = u.gluino) (gauge : 2*v.curvature ≤ 3*u.curvature)
    (hs : L^7*matrixSize A ≤ 4) (x : Fin 2 → ℂ) :
    u.wave * rowSize ((L^4:ℝ) • A.mulVec x) ≤ L^2 * (v.wave * rowSize x) := by
  refine (mul_le_mul_of_nonneg_left (transfer_action A x L) u.positive.1.le).trans ?_
  rw [←mul_assoc,←mul_assoc (L^2)]
  exact mul_le_mul_of_nonneg_right (transfer_price hL spacing fixed gauge hs) (rowSize_nonneg x)

#print axioms XuGap.SelectedSector.ProbeScale.step
#print axioms XuGap.SelectedSector.transfer_price
#print axioms XuGap.SelectedSector.transfer_lower
end XuGap.SelectedSector
