import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The finite algebra of the two-bin Ward moment subtraction and the real
sine derivative. Does not formalize the original signed Wilson Ward law,
source covariance, or any analytic uniform decay. -/
namespace D06R115Ward

theorem linearMomentLock {R : Type*} [CommRing R] (κ A C D : R) :
    -κ*(A-C)+(A-κ*C)+(D-A)-(D-κ*A)=0 := by
  ring

theorem unmatchedMomentLock {R : Type*} [CommRing R] (κ A A' C D : R) :
    -κ*(A-C)+(A-κ*C)+(D-A')-(D-κ*A')=(κ-1)*(A'-A) := by
  ring

theorem lockErrorDecomposition {R : Type*} [CommRing R]
    (κ A C D e1 e2 e3 e4 : R) :
    -κ*(A-C+e1)+(A-κ*C+e2)+(D-A+e3)-(D-κ*A+e4) =
      -κ*e1+e2+e3-e4 := by
  ring

theorem lockErrorBound (κ q e1 e2 e3 e4 : ℝ) (hκ : 0 ≤ κ)
    (h1 : |e1| ≤ q) (h2 : |e2| ≤ q) (h3 : |e3| ≤ q) (h4 : |e4| ≤ q) :
    |-κ*e1+e2+e3-e4| ≤ (κ+3)*q := by
  have hk : |-κ*e1| ≤ κ*q := by
    rw [abs_mul, abs_neg, abs_of_nonneg hκ]
    exact mul_le_mul_of_nonneg_left h1 hκ
  have h12 : |-κ*e1+e2| ≤ κ*q+q :=
    (abs_add_le (-κ*e1) e2).trans (add_le_add hk h2)
  have h123 : |-κ*e1+e2+e3| ≤ κ*q+q+q :=
    (abs_add_le (-κ*e1+e2) e3).trans (add_le_add h12 h3)
  have hneg : |-e4| ≤ q := by simpa only [abs_neg] using h4
  have ht : |(-κ*e1+e2+e3)+(-e4)| ≤ κ*q+q+q+q :=
    (abs_add_le (-κ*e1+e2+e3) (-e4)).trans (add_le_add h123 hneg)
  calc
    |-κ*e1+e2+e3-e4| = |(-κ*e1+e2+e3)+(-e4)| := by rw [sub_eq_add_neg]
    _ ≤ κ*q+q+q+q := ht
    _ = (κ+3)*q := by ring

theorem centeredSinDiff (x u : ℝ) :
    (Real.sin (x+u) - Real.sin (x-u))/2 =
      Real.sin u * Real.cos x := by
  rw [Real.sin_add, Real.sin_sub]
  ring

theorem periodicSubtractedDiff (x u t w : ℝ) (hw : Real.sin w ≠ 0) :
    ((Real.sin (x+u) - Real.sin u / Real.sin w * Real.sin (t+w)) -
     (Real.sin (x-u) - Real.sin u / Real.sin w * Real.sin (t-w)))/2 =
       Real.sin u * (Real.cos x - Real.cos t) := by
  rw [Real.sin_add, Real.sin_sub, Real.sin_add, Real.sin_sub]
  field_simp
  ring

theorem weightedShell (W r M K : ℝ) (hr : 0 < r) (_hW : 0 ≤ W)
    (hM : 0 ≤ M) (hB : M ≤ K/r^2) :
    min (W^2*r^2) 1 * M ≤ W^2*K := by
  calc
    min (W^2*r^2) 1 * M ≤ (W^2*r^2)*M :=
      mul_le_mul_of_nonneg_right (min_le_left ..) hM
    _ ≤ (W^2*r^2)*(K/r^2) :=
      mul_le_mul_of_nonneg_left hB (by positivity)
    _ = W^2*K := by field_simp

#print axioms linearMomentLock
#print axioms unmatchedMomentLock
#print axioms lockErrorDecomposition
#print axioms lockErrorBound
#print axioms centeredSinDiff
#print axioms periodicSubtractedDiff
#print axioms weightedShell
end D06R115Ward
