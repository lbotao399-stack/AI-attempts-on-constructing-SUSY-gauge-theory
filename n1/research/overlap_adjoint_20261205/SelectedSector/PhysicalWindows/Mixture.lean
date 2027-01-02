import PhysicalWindows.Mask
import PhysicalWindows.Incidence

/-! Scalar combinations of the actual weighted channels. The square budget includes the inverse direct or noise factor and the output color rotation. -/
namespace XuGap.PhysicalWindows
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 ActualNativeAdditiveAxialCurl851
  ActualNativeSignedRootedPredictor851 ActualNativeLocalGapRow851 ActualNativeFlatPatchGap851
  ActualNativeAxialWitnessGenerator851 ActualNativeGeneratedFlatGap851
open Sprint19 ActualFullGramEnergy851
variable {n : ℕ} [NeZero n] {B Kf Kc Kt : ℕ} {I F : Type}
variable {active : Finset (Coordinate n)} {e : Link n}
    {P : Finset (CurlRead n)} {Q : Cochain n → ℝ}

open Matrix
variable {x : Coordinate n} {Z : Link n → Matrix (Fin 3) (Fin 3) ℝ}
variable [Fintype F] {W : Windows I (Coordinate n)} {V : Rows (Coordinate n) F}
    {a : F → Coordinate n} {R : ℕ} {A D t : ℝ} {w : F → ℝ}

def combine (V : Rows (Coordinate n) F) (a : F → Coordinate n)
    (R : ℕ) (x : Coordinate n) (w : F → ℝ) (z : Coordinate n) :=
  ∑ j ∈ neighborhood R a x, w j * V.L j z

def defect (W : Windows I (Coordinate n)) (V : Rows (Coordinate n) F)
    (a : F → Coordinate n) (R : ℕ) (Z : Link n → Matrix (Fin 3) (Fin 3) ℝ)
    (x : Coordinate n) (Q : Cochain n → ℝ) (w : F → ℝ) (z : Coordinate n) :=
  if z ∈ W.active then component Z x Q z - combine V a R x w z else 0

def Compare (W : Windows I (Coordinate n)) (V : Rows (Coordinate n) F)
    (a : F → Coordinate n) (R : ℕ) (Z : Link n → Matrix (Fin 3) (Fin 3) ℝ)
    (x : Coordinate n) (A D t : ℝ) (Q : Cochain n → ℝ) : Prop :=
  ∃ w : F → ℝ, (∑ j ∈ neighborhood R a x, (w j)^2) ≤ A^2 ∧
    (∀ z ∈ W.active, near R x z → |component Z x Q z - combine V a R x w z| ≤ D*t) ∧
    ∀ z ∈ W.active, ¬ near R x z → component Z x Q z = combine V a R x w z

omit [NeZero n] [Fintype F] in
theorem weighted_row (u : Coordinate n → ℝ) (j : F) :
    selectedLinearValue W V j u = ∑ z, V.L j z * project W.active u z := by
  unfold selectedLinearValue
  refine Finset.sum_congr rfl fun z _ => ?_
  by_cases h : z ∈ W.active <;> simp [Windows.coeff,project,h]

theorem combined_row (u : Coordinate n → ℝ) :
    ∑ z, combine V a R x w z * project W.active u z =
      ∑ j ∈ neighborhood R a x, w j * selectedLinearValue W V j u := by
  simp only [weighted_row,combine,Finset.sum_mul,Finset.mul_sum,mul_assoc]
  rw [Finset.sum_comm]

end
end XuGap.PhysicalWindows
#print axioms XuGap.PhysicalWindows.combine
#print axioms XuGap.PhysicalWindows.defect
#print axioms XuGap.PhysicalWindows.Compare
#print axioms XuGap.PhysicalWindows.weighted_row
#print axioms XuGap.PhysicalWindows.combined_row
