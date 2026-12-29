import SeaSpectrum
import XuGap.ActualD01SpectralCharge

/-! Distinct endpoints are independent before evaluation. A nonzero
contraction forces equal true heights. No enumeration of eigenvectors enters. -/

noncomputable section
open scoped Matrix
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open XuGap.ActualD01SpectralProjection XuGap.ActualD01NativeInverse
open XuGap.ActualD01SpectralCharge XuGap.ActualU2GWAlgebra
namespace XuGap.PositiveHistory
set_option maxHeartbeats 1000000

variable {n : ℕ} [NeZero n] (β m : ℝ) (U : Config n)
  (ha : gaugeDensity β U ≠ 0)

include ha

theorem projection_mass (c : ℝ) :
    heightProjection U c * massive U m = massive U m * heightProjection U c := by
  have hc : Commute (inverseEnergy U) (overlap U) := by
    unfold inverseEnergy
    change _ * overlap U = overlap U * _
    rw [← mul_assoc (overlap U),← actual_overlap_normal β U ha]
  have ht : Commute (heightProjection U c) (overlap U) :=
    energyMask_commutes U (fun x => decide (x=c^2)) _ hc
  unfold massive
  rw [mul_add,add_mul,mul_smul_comm,mul_one,smul_mul_assoc,one_mul,
    mul_smul_comm,smul_mul_assoc,ht.eq]

theorem projection_inverse (hm : 0 < m) (c : ℝ) :
    heightProjection U c * (massive U m)⁻¹ =
    (massive U m)⁻¹ * heightProjection U c := by
  obtain ⟨hl,hr⟩ := inverse_two_sided _ (massive_unit β U m ha hm)
  calc
    _ = (massive U m)⁻¹ * (massive U m * heightProjection U c) * (massive U m)⁻¹ := by
      rw [← mul_assoc,hl,one_mul]
    _ = _ := by rw [← projection_mass β m U ha,mul_assoc,mul_assoc,hr,mul_one]

theorem projection_charge (c : ℝ) :
    (-charge) * (heightProjection U c)ᵀ = heightProjection U c * (-charge) := by
  have h : (heightProjection U c)ᵀ * charge = charge * heightProjection U c :=
    energy_mask_charge_transpose β U ha _
  have hi : charge (n := n) * (-charge) = 1 := by
    rw [mul_neg,← neg_mul,charge_inverse]
  calc
    _ = (-charge) * ((heightProjection U c)ᵀ * charge) * (-charge) := by
      rw [mul_assoc, mul_assoc,hi,mul_one]
    _ = _ := by rw [h,← mul_assoc,charge_inverse,one_mul]

theorem endpoint_change (hm : 0 < m) (c : ℝ) (v u : Slot n → ℂ) :
    rawPair U m v (u ᵥ* heightProjection U c) =
      rawPair U m (v ᵥ* heightProjection U c) u := by
  unfold rawPair
  rw [← Matrix.mulVec_transpose (heightProjection U c) u,Matrix.dotProduct_mulVec,Matrix.vecMul_vecMul,
    Matrix.vecMul_vecMul,mul_assoc,projection_charge β U ha,← mul_assoc,
    ← projection_inverse β m U ha hm,mul_assoc]

theorem two_endpoints (hm : 0 < m) {b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c)
    (v u : Slot n → ℂ) :
    rawPair U m (v ᵥ* heightProjection U b) (u ᵥ* heightProjection U c) =
      if b = c then binPair U m b v u else 0 := by
  rw [endpoint_change β m U ha hm,Matrix.vecMul_vecMul]
  by_cases h : b = c
  · subst c
    rw [if_pos rfl]
    unfold binPair heightProjection
    rw [energyMask_idempotent]
  · rw [if_neg h,projector_disjoint U hb hc h]
    simp [rawPair]

#print axioms XuGap.PositiveHistory.projection_mass
#print axioms XuGap.PositiveHistory.projection_inverse
#print axioms XuGap.PositiveHistory.projection_charge
#print axioms XuGap.PositiveHistory.endpoint_change
#print axioms XuGap.PositiveHistory.two_endpoints

end XuGap.PositiveHistory
