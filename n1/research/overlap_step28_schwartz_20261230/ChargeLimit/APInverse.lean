import ChargeLimit.APRadius
import ChargeLimit.FermiGreen

/-! Exact inverse of the free massless overlap and its pole denominator. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Screening

open Matrix
open Propagator (fourier frequency momentum)
variable {N : ℕ+} {cut k l p q : Lattice N} {i j : Fin 4}
open Dispersion (Spin Phase Momentum)
open scoped Kronecker
open Dispersion (mass sine symbol energy)
variable {z w : Phase}

def g (z : Phase) : Spin := 1 - (gap z)⁻¹ • slash (sine z)

lemma d_eq (hu : Dispersion.Unitary z) :
    d z = (2 * Dispersion.radius z)⁻¹ • (gap z • (1:Spin) + slash (sine z)) := by
  have hp := hu.pos.ne'
  rw [d,symbol,Dispersion.block,gap,_root_.mul_inv_rev,add_smul,add_assoc,smul_add ((Dispersion.radius z)⁻¹ * (2:ℝ)⁻¹),
    smul_smul,show (Dispersion.radius z)⁻¹ * (2:ℝ)⁻¹ * Dispersion.radius z = 1/2 by
      field_simp]
  module

lemma g_eq (hp : gap z ≠ 0) :
    g z = (gap z)⁻¹ • (gap z • (1:Spin) - slash (sine z)) := by
  rw [g,smul_sub,smul_smul,inv_mul_cancel₀ hp,one_smul]

lemma numerator (hu : Dispersion.Unitary z) :
    (gap z • (1:Spin) + slash (sine z)) * (gap z • 1 - slash (sine z)) =
      (2 * Dispersion.radius z * gap z) • 1 := by
  rw [Matrix.mul_sub,Matrix.add_mul,Matrix.add_mul,slash_sq,smul_mul_assoc,
    Matrix.one_mul,mul_smul_comm,Matrix.mul_one,smul_mul_assoc,Matrix.one_mul,smul_smul,
    add_comm (gap z • slash _),add_sub_add_right_eq_sub]
  rw [← sub_smul]
  have hr := hu.radius_sq
  rw [energy] at hr
  congr 1
  rw [gap]
  nlinarith

lemma dg (hu : Dispersion.Unitary z) (hp : gap z ≠ 0) : d z * g z = 1 := by
  rw [d_eq hu,g_eq hp,smul_mul_assoc,mul_smul_comm,numerator hu,smul_smul,smul_smul]
  have he : (2 * Dispersion.radius z)⁻¹ * (gap z)⁻¹ * (2 * Dispersion.radius z * gap z) = 1 := by
    have hr := hu.pos
    field_simp
  rw [he,one_smul]

end ChargeLimit.Screening
