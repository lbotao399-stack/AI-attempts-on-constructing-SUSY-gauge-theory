import CellMeasure.Weighted

/-! High gluino and low equation rows pay complementary square roots of the actual singular value threshold. No lower bound on the remaining singular values is used. -/
namespace XuGap.SpectralWindows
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
open ModeProduct (weight factor capped)
open PairedCells (cell)
open OrderedBound (length)
variable (c : ι) (u : ℝ)
    (upper : ∀ x, 0 ≤ x → κ x = c → Real.sqrt x ≤ u)
    (lower : ∀ x, 0 ≤ x → κ x = c → u ≤ Real.sqrt x)
    (r : ℝ) (hr : 0 < r)
local notation "T" => ModeProduct.changeBasis (overlap U) r
local notation "P" => cell U κ c
local notation "d" => ModeProduct.spectrum (overlap U)

include hr in
theorem fraction {x : ℝ} (h : 0 ≤ x) : x * factor r x ^ 2 ≤ Real.sqrt x := by
  rw [factor,inv_pow,← div_eq_mul_inv,div_le_iff₀ (pow_pos (ModeProduct.positive r hr x) _)]
  calc
    _ = Real.sqrt x * (weight x)^2 := by
      rw [weight,Real.sq_sqrt (Real.sqrt_nonneg _),← pow_two,Real.sq_sqrt h]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_max_right _ _) _) (Real.sqrt_nonneg _)

include hr lower in
theorem high (p : 0 < u) : ‖P * T‖ ≤ (Real.sqrt u)⁻¹ := by
  rw [PairedCells.diagonal,ModeProduct.diagonal,PowerTrace.mul]
  refine PowerTrace.norm_along _ _ (by positivity) (fun i => ?_)
  by_cases h : κ (d i) = c
  · rw [if_pos h,one_mul,factor,abs_of_pos (inv_pos.mpr (ModeProduct.positive r hr _))]
    exact inv_anti₀ (Real.sqrt_pos.mpr p)
      ((Real.sqrt_le_sqrt (lower _ (ModeProduct.nonnegative D i) h)).trans (le_max_right _ _))
  rw [if_neg h,zero_mul,abs_zero]
  positivity

include hr upper in
theorem low (p : 0 ≤ u) : ‖D * P * T‖ ≤ Real.sqrt u := by
  have a : ‖star (D*P*T) * (D*P*T)‖ ≤ u := by
    rw [mul_assoc,PairedCells.change,← mul_assoc D T P,star_mul,
      PairedCells.self_adjoint,← mul_assoc,mul_assoc (cell U κ c),
      ← pow_one T,ModeProduct.gram,PairedCells.diagonal,PowerTrace.mul,PowerTrace.mul]
    refine PowerTrace.norm_along _ _ p (fun i => ?_)
    by_cases h : κ (d i) = c
    · rw [if_pos h,one_mul,mul_one,abs_of_nonneg
        (mul_nonneg (ModeProduct.nonnegative D i) (sq_nonneg _))]
      exact (fraction r hr (ModeProduct.nonnegative D i)).trans
        (upper _ (ModeProduct.nonnegative D i) h)
    rw [if_neg h,zero_mul,zero_mul,abs_zero]
    exact p
  rw [CStarRing.norm_star_mul_self] at a
  exact (Real.le_sqrt (norm_nonneg _) p).mpr (by rwa [sq])

end

/-! Use the exact U01 powers of the spacing. The same physical test norm works for a high gluino and for a low equation insertion. -/
section
open Matrix ActualFiniteSU2OverlapU01 ActualU2GWAlgebra ActualU2AdmittedSkew ActualU2VacuumSign
open scoped Matrix Matrix.Norms.L2Operator
variable {n : ℕ} [NeZero n] (β : ℝ) (U : Config n) (g : gaugeDensity β U ≠ 0)
    (even : Even n)
local notation "D" => overlap U
local notation "L" => star (overlap U) * overlap U
variable {ι : Type} [DecidableEq ι] (κ : ℝ → ι)
open ModeProduct (weight factor capped)
open PairedCells (cell)
open OrderedBound (length)
variable (c : ι) (u : ℝ)
    (upper : ∀ x, 0 ≤ x → κ x = c → Real.sqrt x ≤ u)
    (lower : ∀ x, 0 ≤ x → κ x = c → u ≤ Real.sqrt x)
    (r : ℝ) (hr : 0 < r)
local notation "T" => ModeProduct.changeBasis (overlap U) r
local notation "P" => cell U κ c
local notation "d" => ModeProduct.spectrum (overlap U)
variable (a t : ℝ) (ha : 0 < a) (ht : 0 < t)
    (f : Slot n → ℂ)
    (bottom : ∀ x, 0 ≤ x → κ x = c → a*t ≤ Real.sqrt x)
    (top : ∀ x, 0 ≤ x → κ x = c → Real.sqrt x ≤ a*t)

include hr ha ht

include bottom in
theorem gluino :
    length ((smearedGluinoRow a f ᵥ* P) ᵥ* T) ≤
      (Real.sqrt t)⁻¹ * (a^2 * length f) := by
  rw [vecMul_vecMul]
  refine (OrderedBound.right _ _).trans ((mul_le_mul_of_nonneg_right
    (high U κ c (a*t) bottom r hr (mul_pos ha ht)) (OrderedBound.positive _)).trans_eq ?_)
  rw [OrderedBound.gluino,Real.sqrt_mul ha.le]
  have p := Real.sqrt_pos.mpr ha
  have q := Real.sqrt_pos.mpr ht
  field_simp

include top in
theorem equation :
    length ((equationRow a masslessTuning U f ᵥ* P) ᵥ* T) ≤
      Real.sqrt t * (a^2 * length f) := by
  have e : equationRow a masslessTuning U f = ((a * Real.sqrt a : ℝ):ℂ) • (f ᵥ* D) := by
    unfold equationRow
    rw [massive_zero]
    rfl
  rw [e,smul_vecMul,smul_vecMul,vecMul_vecMul,vecMul_vecMul,← mul_assoc D P T]
  change length (fun j => ((a * Real.sqrt a : ℝ):ℂ) * (f ᵥ* (D*P*T)) j) ≤ _
  rw [OrderedBound.scalar,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left ((OrderedBound.right _ _).trans
    (mul_le_mul_of_nonneg_right (low U κ c (a*t) top r hr (mul_pos ha ht).le)
      (OrderedBound.positive _))) (by positivity)).trans_eq ?_
  rw [Real.sqrt_mul ha.le]
  linear_combination a * Real.sqrt t * length f * Real.sq_sqrt ha.le

end

end
end XuGap.SpectralWindows
#print axioms XuGap.SpectralWindows.fraction
#print axioms XuGap.SpectralWindows.high
#print axioms XuGap.SpectralWindows.low
#print axioms XuGap.SpectralWindows.gluino
#print axioms XuGap.SpectralWindows.equation
