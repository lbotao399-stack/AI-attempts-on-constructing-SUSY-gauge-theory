import SeaIsotropy.Result

/-! Removing the numerical vacuum exponent before using the small mass. The constant term must vanish. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaChiral

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01 ActualU2GWAlgebra
open SeaSpectator SeaRecords SeaFrames SeaFloor
open ActualU2GaugeMass ActualD01SpectralCharge ActualU2SpinReality ActualU2AdmittedSkew
open SeaHopping
open SeaTranslations
open SeaFilter
open SeaWidths SeaGeometry
open SeaZero
open SeaRatio
open SeaMoment
open SeaLocal
open SeaIsotropy

def Residual (v : ℂ) (z R M : ℝ) : Prop :=
  ∃ (b : ℕ → ℂ) (B : ℝ),
    HasSum (fun j : ℕ => b j * (z : ℂ)^(j+1)) v ∧
    HasSum (fun j : ℕ => ‖b j‖ * R^(j+1)) B ∧ B ≤ M * R

theorem linear_cost {v : ℂ} {z R M : ℝ} (hr : 0 < R)
    (hz : 0 ≤ z) (hu : z ≤ R) (h : Residual v z R M) : ‖v‖ ≤ z * M := by
  obtain ⟨b,B,H,J,K⟩ := h
  have q : ‖v‖ ≤ z / R * B := by
    apply H.norm_le_of_bounded (J.mul_left (z/R))
    intro i
    rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg hz,pow_succ,pow_succ]
    have a := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz hu i) (norm_nonneg (b i))) hz
    calc
      _ = ‖b i‖ * z^i * z := by ring
      _ ≤ ‖b i‖ * R^i * z := a
      _ = _ := by field_simp; ring
  apply q.trans
  rw [div_mul_eq_mul_div,div_le_iff₀ hr,mul_assoc]
  exact mul_le_mul_of_nonneg_left K hz

#print axioms XuGap.SeaChiral.Residual
#print axioms XuGap.SeaChiral.linear_cost

end XuGap.SeaChiral
