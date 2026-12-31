import PhysicalWindows.Difference

/-! Two Cauchy inequalities. Each coefficient error has size at most the fixed stencil constant times the physical scale. -/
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

def rowEnergy (W : Windows I (Coordinate n)) (V : Rows (Coordinate n) F)
    (a : F → Coordinate n) (R : ℕ) (x : Coordinate n) (u : Coordinate n → ℝ) :=
  ∑ j ∈ neighborhood R a x, (selectedLinearValue W V j u)^2

def localEnergy (W : Windows I (Coordinate n)) (R : ℕ) (x : Coordinate n)
    (u : Coordinate n → ℝ) :=
  ∑ z ∈ neighborhood R id x, if z ∈ W.active then (u z)^2 else (0:ℝ)

def rowCost (W : Windows I (Coordinate n)) (V : Rows (Coordinate n) F)
    (a : F → Coordinate n) (R : ℕ) (x : Coordinate n) (A D t : ℝ) (u : Coordinate n → ℝ) :=
  2*A^2 * rowEnergy W V a R x u + 2*(multiplicity R:ℝ)*(D*t)^2 * localEnergy W R x u

theorem rowCost_nn (u : Coordinate n → ℝ) : 0 ≤ rowCost W V a R x A D t u := by
  have a1 : 0 ≤ rowEnergy W V a R x u := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have a2 : 0 ≤ localEnergy W R x u := Finset.sum_nonneg (fun _ _ => ite_nonneg (sq_nonneg _) le_rfl)
  unfold rowCost
  positivity

theorem defect_cap (price : ∀ z ∈ W.active, near R x z →
      |component Z x Q z - combine V a R x w z| ≤ D*t) :
    (∑ z ∈ neighborhood R id x, (defect W V a R Z x Q w z)^2) ≤
        (multiplicity R:ℝ)*(D*t)^2 := by
  refine (Finset.sum_le_card_nsmul _ _ ((D*t)^2) ?_).trans ?_
  · intro z hz
    by_cases g : z ∈ W.active
    · rw [defect,if_pos g]
      exact sq_le_sq.mpr ((price z g (in_neighborhood.mp hz)).trans (le_abs_self _))
    simp only [defect,if_neg g,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow]
    exact sq_nonneg _
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast (local_count (x := x) (R := R))) (sq_nonneg _)

end
end XuGap.PhysicalWindows
#print axioms XuGap.PhysicalWindows.rowEnergy
#print axioms XuGap.PhysicalWindows.localEnergy
#print axioms XuGap.PhysicalWindows.rowCost
#print axioms XuGap.PhysicalWindows.rowCost_nn
#print axioms XuGap.PhysicalWindows.defect_cap
