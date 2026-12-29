import SeaCentered

/-! The same two inverse strengths control an opposite-Weyl line
on any part of a sharp low window, including the original kernel. -/

noncomputable section
open scoped Matrix
open Finset XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open XuGap.ActualD01SpectralProjection XuGap.ActualD01NativeInverse
open XuGap.ActualD01SpectralCharge XuGap.ActualU2GWAlgebra XuGap.ActualU2SpinReality
namespace XuGap.PositiveHistory
set_option maxHeartbeats 1500000

variable {n : ℕ} [NeZero n] (β m : ℝ) (U : Config n) (ha : gaugeDensity β U ≠ 0)

theorem projected_energy (c : ℝ) (v : Slot n → ℂ) :
    (v ᵥ* heightProjection U c) ᵥ* inverseEnergy U =
      ((c^2:ℝ):ℂ) • (v ᵥ* heightProjection U c) := by
  have h : Commute (heightProjection U c) (inverseEnergy U) :=
    energyMask_commutes U _ _ (Commute.refl _)
  rw [Matrix.vecMul_vecMul,h.eq,height_energy,row_scalar]

theorem height_star_norm (c : ℝ) (hc : 0 ≤ c) (v : Slot n → ℂ) :
    rowSize ((v ᵥ* heightProjection U c) ᵥ* star (overlap U)) =
    c * rowSize (v ᵥ* heightProjection U c) := by
  have h : rowSize ((v ᵥ* heightProjection U c) ᵥ* star (overlap U)) ^ 2 =
      (c * rowSize (v ᵥ* heightProjection U c)) ^ 2 := by
    apply Complex.ofReal_injective
    rw [size_matrix,star_star,← inverseEnergy,projected_energy,smul_dotProduct,smul_eq_mul,
      mul_pow,Complex.ofReal_mul,size_square]
  exact (sq_eq_sq₀ (size_nonneg _) (mul_nonneg hc (size_nonneg _))).mp h

include ha

theorem opposite_zero (c : ℝ) (v u : Slot n → ℂ)
    (hv : v ᵥ* chir = -v) (hu : u ᵥ* chir = u) :
    ((v ᵥ* heightProjection U c) ᵥ* (-charge)) ⬝ᵥ (u ᵥ* heightProjection U c) = 0 := by
  have h : Commute (heightProjection U c) chir :=
    energyMask_commutes U _ _ (energy_chir_commutes β U ha)
  have ht : (-charge:Op n) * chir = chir * (-charge) := by
    rw [neg_mul,mul_neg,native_charge_chir]
  have hp : chir *ᵥ (u ᵥ* heightProjection U c) = u ᵥ* heightProjection U c := by
    rw [← Matrix.vecMul_transpose,chir_transpose,Matrix.vecMul_vecMul,h.eq,
      ← Matrix.vecMul_vecMul,hu]
  have hq : ((v ᵥ* heightProjection U c) ᵥ* (-charge)) ᵥ* chir =
      -((v ᵥ* heightProjection U c) ᵥ* (-charge)) := by
    rw [Matrix.vecMul_vecMul,ht,← Matrix.vecMul_vecMul,Matrix.vecMul_vecMul v,h.eq,
      ← Matrix.vecMul_vecMul,hv,Matrix.neg_vecMul,Matrix.neg_vecMul]
  let x := (v ᵥ* heightProjection U c) ᵥ* (-charge)
  let y := u ᵥ* heightProjection U c
  have e : x ⬝ᵥ y = -(x ⬝ᵥ y) := by
    calc
      _ = x ⬝ᵥ chir *ᵥ y := by rw [show chir *ᵥ y = y from hp]
      _ = _ := by rw [Matrix.dotProduct_mulVec,show x ᵥ* chir = -x from hq,neg_dotProduct]
  change x ⬝ᵥ y = 0
  linear_combination e / 2

theorem projected_mass_square (c : ℝ) (v : Slot n → ℂ) :
    (v ᵥ* heightProjection U c) ᵥ* (star (massive U m) * massive U m) =
      ((m^2 + (1-m^2)*c^2:ℝ):ℂ) • (v ᵥ* heightProjection U c) := by
  rw [mass_square β m U ha,Matrix.vecMul_add,row_scalar,row_scalar,Matrix.vecMul_one,
    projected_energy,smul_smul,← add_smul,Complex.ofReal_add,Complex.ofReal_mul]

theorem projected_mass_norm (c : ℝ) (v : Slot n → ℂ) :
    rowSize ((v ᵥ* heightProjection U c) ᵥ* massive U m)^2 =
    (m^2 + (1-m^2)*c^2) * rowSize (v ᵥ* heightProjection U c)^2 := by
  apply Complex.ofReal_injective
  rw [size_matrix,← mass_normal β m U ha,projected_mass_square β m U ha,
    smul_dotProduct,smul_eq_mul,Complex.ofReal_mul,size_square]

variable (hm : 0 < m)
include hm

theorem projected_inverse_norm (hm' : m ≤ 1) (c : ℝ) (v : Slot n → ℂ) :
    rowSize (v ᵥ* heightProjection U c) =
    Real.sqrt (m^2 + (1-m^2)*c^2) *
      rowSize ((v ᵥ* (massive U m)⁻¹) ᵥ* heightProjection U c) := by
  have e : (v ᵥ* (massive U m)⁻¹ ᵥ* heightProjection U c) ᵥ* massive U m =
      v ᵥ* heightProjection U c := by
    rw [Matrix.vecMul_vecMul,projection_mass β m U ha,← Matrix.vecMul_vecMul,
      Matrix.vecMul_vecMul v,(inverse_two_sided _ (massive_unit β U m ha hm)).1,Matrix.vecMul_one]
  have h := projected_mass_norm β m U ha c (v ᵥ* (massive U m)⁻¹)
  rw [e] at h
  have h0 : 0 ≤ m^2 + (1-m^2)*c^2 :=
    add_nonneg (sq_nonneg _) (mul_nonneg (by nlinarith) (sq_nonneg _))
  exact (sq_eq_sq₀ (size_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (size_nonneg _))).mp
    (by rw [mul_pow,Real.sq_sqrt h0]; exact h)

theorem height_inverse_row (c : ℝ) (v : Slot n → ℂ) :
    ((m^2 + (1-m^2)*c^2:ℝ):ℂ) • ((v ᵥ* heightProjection U c) ᵥ* (massive U m)⁻¹) =
      (v ᵥ* heightProjection U c) ᵥ* star (massive U m) := by
  have h := congrArg (fun x => x ᵥ* (massive U m)⁻¹) (projected_mass_square β m U ha c v)
  dsimp only at h
  rw [Matrix.vecMul_smul,Matrix.vecMul_vecMul,mul_assoc,
    (inverse_two_sided _ (massive_unit β U m ha hm)).2,mul_one] at h
  exact h.symm

#print axioms XuGap.PositiveHistory.projected_energy
#print axioms XuGap.PositiveHistory.height_star_norm
#print axioms XuGap.PositiveHistory.opposite_zero
#print axioms XuGap.PositiveHistory.projected_mass_square
#print axioms XuGap.PositiveHistory.projected_mass_norm
#print axioms XuGap.PositiveHistory.projected_inverse_norm
#print axioms XuGap.PositiveHistory.height_inverse_row

end XuGap.PositiveHistory
