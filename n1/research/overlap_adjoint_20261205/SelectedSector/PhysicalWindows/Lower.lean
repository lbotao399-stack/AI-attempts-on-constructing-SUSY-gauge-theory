import PhysicalWindows.Patch

/-! The lower spectral input in (10.17) is derived on the whole identity-completed Gram, retaining the original active and frozen sets. -/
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

open ActualSelectedGramWindowBinding851

def lower (B Kf Kc Kt R : ℕ) (A : ℝ) : ℝ :=
  1 / (2 + 2*(cost B Kf Kc Kt * (2*A^2))*(multiplicity R:ℝ))

def absorbed (B Kf Kc Kt R : ℕ) (D t : ℝ) : Prop :=
  (cost B Kf Kc Kt * (2*(multiplicity R:ℝ)*(D*t)^2))*(multiplicity R:ℝ) ≤ 1/2

theorem cost_nn : 0 ≤ cost B Kf Kc Kt := by unfold cost; positivity

theorem lower_range : 0 < lower B Kf Kc Kt R A ∧ lower B Kf Kc Kt R A < 1 := by
  have h : 0 ≤ cost B Kf Kc Kt := cost_nn
  unfold lower
  have b : 0 ≤ 2*(cost B Kf Kc Kt * (2*A^2))*(multiplicity R:ℝ) := by positivity
  exact ⟨by positivity,(div_lt_one (by positivity)).mpr (by linarith)⟩

theorem full_lower [DecidableEq F] (hn : 1 < n) (hc : colors W.active)
    (patch : ∀ x ∈ W.active, Patch W V a B Kf Kc Kt R A D t x)
    (ht : absorbed B Kf Kc Kt R D t) :
    (fullSelectedGram W V - lower B Kf Kc Kt R A • (1 : Matrix (Coordinate n) (Coordinate n) ℝ)).PosSemidef := by
  have h : 0 ≤ cost B Kf Kc Kt := cost_nn
  refine actualSelectedFullGapWithError W V (neighborhood R a) (neighborhood R id)
    (cost B Kf Kc Kt * (2*A^2)) (cost B Kf Kc Kt * (2*(multiplicity R:ℝ)*(D*t)^2)) _
    (multiplicity R) (multiplicity R) (by positivity) (by positivity)
    lower_range.1.le lower_range.2.le ?_ ht (incidence _ _) (incidence _ _) ?_
  · unfold lower
    rw [one_div,← div_eq_inv_mul,div_le_one (by positivity)]
    linarith
  intro u x hx
  refine ((patch x hx).bound hn hc hx u).trans_eq ?_
  unfold rowCost rowEnergy localEnergy
  ring

end
end XuGap.PhysicalWindows
#print axioms XuGap.PhysicalWindows.lower
#print axioms XuGap.PhysicalWindows.absorbed
#print axioms XuGap.PhysicalWindows.cost_nn
#print axioms XuGap.PhysicalWindows.lower_range
#print axioms XuGap.PhysicalWindows.full_lower
