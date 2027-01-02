import PhysicalWindows.Predictor

/-! Use each patch's own real color frame. Constant rotation by its inverse at the tested link returns exactly the original component at that link. -/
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

def colors (active : Finset (Coordinate n)) : Prop :=
  ∀ f i j, (f,i) ∈ active → (f,j) ∈ active

def turn (e : Link n) (u : Coordinate n → ℝ) (z : Coordinate n) :=
  ∑ j, ((Z e)ᵀ * Z z.1) z.2 j * u (z.1,j)

omit [NeZero n] in
theorem based (h : (Z e)ᵀ * Z e = 1) (u : Coordinate n → ℝ) (c : Fin 3) :
    turn Z e u (e,c) = u (e,c) := by
  simp [turn,h,Matrix.one_apply]

def component (x : Coordinate n) (Q : Cochain n → ℝ) (z : Coordinate n) :=
  Q (spike x.2 (z.1,x.2)) * ((Z x.1)ᵀ * Z z.1) x.2 z.2

omit [NeZero n] in
theorem other_color {c j : Fin 3} (h : entries Q) (f : Link n) (hj : c ≠ j) :
    Q (spike c (f,j)) = 0 := by
  have a := h (fun _ => 0) c
  simp only [mul_zero,Finset.sum_const_zero] at a
  have e : spike c (f,j) = fun _ => 0 := by
    funext g
    simp [spike,hj]
  rw [e,a]

omit [NeZero n] in
theorem collapse (h : entries Q) (u : Coordinate n → ℝ) (c : Fin 3) :
    Q (fun f => u (f,c)) = ∑ f, Q (spike c (f,c))*u (f,c) := by
  rw [h u c,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [Finset.sum_eq_single c]
  · intro j _ hj
    rw [other_color h f (Ne.symm hj),zero_mul]
  simp

end
end XuGap.PhysicalWindows
#print axioms XuGap.PhysicalWindows.colors
#print axioms XuGap.PhysicalWindows.turn
#print axioms XuGap.PhysicalWindows.based
#print axioms XuGap.PhysicalWindows.component
#print axioms XuGap.PhysicalWindows.other_color
#print axioms XuGap.PhysicalWindows.collapse
