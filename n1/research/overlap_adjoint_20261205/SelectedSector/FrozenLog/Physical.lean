import FrozenLog.Ordered

/-! Two ordered strings of unscaled left increments give the physical estimate at every fixed order. They may share variables, including repeated and opposite variations. -/
namespace XuGap.FrozenLog
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1GaugeAdmissionU01
open ActualNativeCurvatureChord851 (chord)
open PatchGap (rot coord)
open HeldChart (link lie logarithm)
open Filter Topology
open scoped ContDiff

open HeldChart (speed)
open ActualNativeCurvatureChord851 ActualNativeAdjointPathLipschitz851
open ActualNativeAdditiveAxialCurl851 ActualNativeLocalGapRow851
variable {N : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {t D B : ℝ} {x : E} {U V : E → SU2}

open scoped Matrix.Norms.Operator
open HeldChart (left link)
variable (A : List (E →L[ℝ] (Fin 3 → ℝ))) (g : SU2)

variable (R : List (E →L[ℝ] (Fin 3 → ℝ))) (h : SU2) (p : Profile) {c : ℝ}

def orderedRate (N : ℕ) (D : ℝ) := 2 * (N * (up * rate N D))

theorem ordered_nn (N : ℕ) (hd : 0 ≤ D) : 0 ≤ orderedRate N D := by
  have := zero_le_one.trans up_le
  have := rate_nn N hd
  unfold orderedRate
  positivity

theorem steps (ht : 0 ≤ t) (lt : t ≤ 1) (hd : 0 ≤ D)
    (le : ∀ L ∈ A, ‖L‖ ≤ D) (len : A.length ≤ N) :
    ∀ᶠ w in 𝓝 (0:E), speed N w t (orderedRate N D)
      (fun y => fundamental (successive A g t y)) := by
  filter_upwards [sequence_rate A g N ht lt hd le] with x hx
  have nn := mul_nonneg (zero_le_one.trans up_le) (rate_nn N hd)
  exact from_angular (faster hx ht (mul_nonneg (Nat.cast_nonneg _) nn)
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr len) nn))

theorem ordered (hc : 0 < c) (ht : 0 < t) (lt : t ≤ 1) (hd : 0 ≤ D)
    (le : ∀ L ∈ A, ‖L‖ ≤ D) (le' : ∀ L ∈ R, ‖L‖ ≤ D)
    (len : A.length ≤ N) (len' : R.length ≤ N) (j : ℕ) (hj : j ≤ N) :
    ‖iteratedFDeriv ℝ j (fun y =>
      relative p c t (successive A g 1 y) (successive R h 1 y)) 0‖ ≤
      ((slope N*orderedRate N D)^j * cost p N hc) * t ^ (1 - (j:ℤ)) :=
  physical_power p hc ht lt (ordered_nn N hd)
    (steps A g zero_le_one le_rfl hd le len).self_of_nhds
    (steps R h zero_le_one le_rfl hd le' len').self_of_nhds j hj

end
end XuGap.FrozenLog
#print axioms XuGap.FrozenLog.orderedRate
#print axioms XuGap.FrozenLog.ordered_nn
#print axioms XuGap.FrozenLog.steps
#print axioms XuGap.FrozenLog.ordered
