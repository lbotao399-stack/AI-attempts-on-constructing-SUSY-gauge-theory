import HeightLabels.Integral

/-! On a whole sharp cell the change of basis is scalar. The equation cost vanishes on the kernel even if the source is allowed to saturate other zero modes. -/
namespace XuGap.HeightBalance
noncomputable section
open scoped BigOperators

section
open Matrix ActualFiniteSU2OverlapU01 ActualU2GWAlgebra ActualU2AdmittedSkew ActualU2VacuumSign
open scoped Matrix Matrix.Norms.L2Operator
variable {n : ℕ} [NeZero n] (β : ℝ) (U : Config n) (g : gaugeDensity β U ≠ 0)
    (even : Even n)
local notation "D" => overlap U
local notation "L" => star (overlap U) * overlap U
variable {ι : Type} [DecidableEq ι] (κ : ℝ → ι)
open OrderedBound (length)
open HeightLabels (height)
open PairedCells (cell)
variable (h : SharpVariation.separates U κ) (c : ι) (r : ℝ) (hr : 0 < r)
local notation "T" => ModeProduct.changeBasis (overlap U) r
local notation "P" => cell U κ c
local notation "d" => ModeProduct.spectrum (overlap U)
local notation "v" => height U κ c
local notation "m" => max r (Real.sqrt (height U κ c))

include h

theorem scalar : P * T = ((m⁻¹:ℝ):ℂ) • P := by
  rw [PairedCells.diagonal,ModeProduct.diagonal,PowerTrace.mul,ModeProduct.scale]
  congr 1
  funext i
  by_cases e : κ (d i) = c
  · rw [if_pos e,one_mul,mul_one,HeightLabels.value U κ h c i e]
    rfl
  rw [if_neg e,zero_mul,mul_zero]

theorem dirac : ‖D * P‖ ≤ v := by
  have y : ‖star (D*P) * (D*P)‖ ≤ v^2 := by
    rw [star_mul,PairedCells.self_adjoint,← mul_assoc,
      mul_assoc (cell U κ c),ModeProduct.diagonalize,PairedCells.diagonal,
      PowerTrace.mul,PowerTrace.mul]
    refine PowerTrace.norm_along _ _ (sq_nonneg _) (fun i => ?_)
    by_cases e : κ (d i) = c
    · rw [if_pos e,one_mul,mul_one,HeightLabels.value U κ h c i e,
        Real.sq_sqrt (ModeProduct.nonnegative D i),abs_of_nonneg (ModeProduct.nonnegative D i)]
    rw [if_neg e,zero_mul,zero_mul,abs_zero]
    exact sq_nonneg _
  rw [CStarRing.norm_star_mul_self] at y
  exact le_of_sq_le_sq (by rwa [sq]) (Real.sqrt_nonneg _)

include hr

theorem gluino : ‖P*T‖ ≤ m⁻¹ := by
  rw [PairedCells.diagonal,ModeProduct.diagonal,PowerTrace.mul]
  refine PowerTrace.norm_along _ _ (by positivity) (fun i => ?_)
  by_cases e : κ (d i) = c
  · rw [if_pos e,one_mul,HeightLabels.value U κ h c i e,ModeProduct.factor,
      abs_of_pos (inv_pos.mpr (ModeProduct.positive r hr _))]
    exact le_rfl
  rw [if_neg e,zero_mul,abs_zero]
  positivity

theorem kinetic : ‖D*P*T‖ ≤ Real.sqrt v := by
  have t : 0 < m := hr.trans_le (le_max_left _ _)
  rw [mul_assoc,scalar U κ h,Matrix.mul_smul,norm_smul,Complex.norm_real,
    Real.norm_of_nonneg (inv_pos.mpr t).le,inv_mul_le_iff₀ t]
  refine (dirac U κ h c).trans ?_
  exact (le_of_eq (Real.mul_self_sqrt (show 0 ≤ v from Real.sqrt_nonneg _)).symm).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _))

end

/-! Each projected test retains its own Euclidean norm. The height factors for equation and gluino rows are reciprocal away from zero, with a positive floor on the denominator only. -/
section
open Matrix ActualFiniteSU2OverlapU01 ActualU2GWAlgebra ActualU2AdmittedSkew ActualU2VacuumSign
open scoped Matrix Matrix.Norms.L2Operator
variable {n : ℕ} [NeZero n] (β : ℝ) (U : Config n) (g : gaugeDensity β U ≠ 0)
    (even : Even n)
local notation "D" => overlap U
local notation "L" => star (overlap U) * overlap U
variable {ι : Type} [DecidableEq ι] (κ : ℝ → ι)
open OrderedBound (length)
open HeightLabels (height)
open PairedCells (cell)
variable (h : SharpVariation.separates U κ) (c : ι) (r : ℝ) (hr : 0 < r)
local notation "T" => ModeProduct.changeBasis (overlap U) r
local notation "P" => cell U κ c
local notation "d" => ModeProduct.spectrum (overlap U)
local notation "v" => height U κ c
local notation "m" => max r (Real.sqrt (height U κ c))
variable (a : ℝ) (ha : 0 < a) (f : Slot n → ℂ)

include hr h

theorem smear :
    length ((smearedGluinoRow a f ᵥ* P) ᵥ* T) ≤
      Real.sqrt a / m * (a^2 * length (f ᵥ* P)) := by
  have y : smearedGluinoRow a f ᵥ* P = smearedGluinoRow a (f ᵥ* P) ᵥ* P := by
    change ((((a^2*Real.sqrt a:ℝ):ℂ) • f) ᵥ* P) =
      ((((a^2*Real.sqrt a:ℝ):ℂ) • (f ᵥ* P)) ᵥ* P)
    rw [smul_vecMul,smul_vecMul,vecMul_vecMul,PairedCells.projector]
  rw [y,vecMul_vecMul]
  refine (OrderedBound.right _ _).trans ((mul_le_mul_of_nonneg_right (gluino U κ h c r hr)
    (OrderedBound.positive _)).trans_eq ?_)
  rw [OrderedBound.gluino,div_eq_mul_inv]
  ring

include g ha in
theorem equation :
    length ((equationRow a masslessTuning U f ᵥ* P) ᵥ* T) ≤
      Real.sqrt v / Real.sqrt a * (a^2 * length (f ᵥ* P)) := by
  have e : equationRow a masslessTuning U f = ((a * Real.sqrt a : ℝ):ℂ) • (f ᵥ* D) := by
    unfold equationRow
    rw [massive_zero]
    rfl
  have d₀ : (f ᵥ* D) ᵥ* P = (f ᵥ* P) ᵥ* (D*P) := by
    rw [vecMul_vecMul,vecMul_vecMul,← mul_assoc,(PairedCells.commute β U κ c g).eq,
      mul_assoc D P P,PairedCells.projector]
  rw [e,smul_vecMul,d₀,smul_vecMul,vecMul_vecMul (f ᵥ* P)]
  change length (fun j => ((a * Real.sqrt a : ℝ):ℂ) * ((f ᵥ* P) ᵥ* (D*P*T)) j) ≤ _
  rw [OrderedBound.scalar,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left ((OrderedBound.right _ _).trans
    (mul_le_mul_of_nonneg_right (kinetic U κ h c r hr)
      (OrderedBound.positive _))) (by positivity)).trans_eq ?_
  have t := Real.sqrt_pos.mpr ha
  rw [div_mul_eq_mul_div,eq_div_iff t.ne']
  linear_combination a * Real.sqrt v * length (f ᵥ* P) * Real.sq_sqrt ha.le

end

end
end XuGap.HeightBalance
#print axioms XuGap.HeightBalance.scalar
#print axioms XuGap.HeightBalance.dirac
#print axioms XuGap.HeightBalance.gluino
#print axioms XuGap.HeightBalance.kinetic
#print axioms XuGap.HeightBalance.smear
#print axioms XuGap.HeightBalance.equation
