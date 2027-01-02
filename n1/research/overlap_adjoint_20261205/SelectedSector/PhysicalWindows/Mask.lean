import PhysicalWindows.Gauge

/-! Commuting the original color projection with the fixed gauge uses the common active-link roster. -/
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
variable {x : Coordinate n} (Z : Link n → Matrix (Fin 3) (Fin 3) ℝ)

def project (active : Finset (Coordinate n)) (u : Coordinate n → ℝ) (z : Coordinate n) :=
  if z ∈ active then u z else 0

omit [NeZero n] in
theorem slice_turn (hc : colors active) (u : Coordinate n → ℝ) :
    slice active (turn Z x.1 u) x.2 = fun f => turn Z x.1 (project active u) (f,x.2) := by
  funext f
  by_cases g : (f,x.2) ∈ active
  · simp only [slice,if_pos g,turn,project]
    exact Finset.sum_congr rfl (fun j _ => by rw [if_pos (hc f x.2 j g)])
  have a (j : Fin 3) : (f,j) ∉ active := fun h => g (hc f j x.2 h)
  simp [slice,g,turn,project,a]

omit [NeZero n] in
theorem expansion (hc : colors active) (h : entries Q) (u : Coordinate n → ℝ) :
    Q (slice active (turn Z x.1 u) x.2) = ∑ z, component Z x Q z * project active u z := by
  rw [slice_turn Z hc,collapse h (turn Z x.1 (project active u)) x.2]
  simp only [Fintype.sum_prod_type,turn,Finset.mul_sum,component,mul_assoc]

end
end XuGap.PhysicalWindows
#print axioms XuGap.PhysicalWindows.project
#print axioms XuGap.PhysicalWindows.slice_turn
#print axioms XuGap.PhysicalWindows.expansion
