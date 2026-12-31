import FrozenLog.Return

/-! An ordered list of left increments. Each occurrence acts at its own parameter and in its given position. A zero direction leaves the corresponding input unchanged. -/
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

def successive : List (E →L[ℝ] (Fin 3 → ℝ)) → SU2 → ℝ → E → SU2
  | [], g, _, _ => g
  | L::s, g, t, w => link (t • L w) * successive s g t w

theorem base (t : ℝ) : successive A g t 0 = g := by
  induction A with
  | nil => rfl
  | cons L s h => simp [successive,h,HeldChart.link_zero]

theorem increment (L : E →L[ℝ] (Fin 3 → ℝ)) (N : ℕ)
    (ht : 0 ≤ t) (lt : t ≤ 1) (hd : 0 ≤ D) (le : ‖L‖ ≤ D) :
    ∀ᶠ w in 𝓝 (0:E), angular N w t (up * rate N D) (fun v => link (t • L v)) := by
  have h := HeldChart.left_rate (fun _ : Unit => L) (fun _ => (1:SU2)) ht lt hd
    (fun _ => le) (HeldChart.all_controls N).choose_spec.1 (HeldChart.all_controls N).choose_spec.2
  filter_upwards [h] with w hw
  have v := hw ()
  simp only [left,mul_one] at v
  exact to_angular v

theorem sequence_rate (N : ℕ) (ht : 0 ≤ t) (lt : t ≤ 1) (hd : 0 ≤ D)
    (le : ∀ L ∈ A, ‖L‖ ≤ D) :
    ∀ᶠ w in 𝓝 (0:E), angular N w t (A.length * (up*rate N D)) (successive A g t) := by
  induction A with
  | nil =>
    simp only [List.length_nil,Nat.cast_zero,zero_mul]
    exact Eventually.of_forall fun x => stationary N x g ht
  | cons L s ih =>
    have b := increment L N ht lt hd (le _ (by simp))
    filter_upwards [b,ih (fun z hz => le z (by simp [hz]))] with x hx hy
    have nn := mul_nonneg (zero_le_one.trans up_le) (rate_nn N hd)
    rw [List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm]
    exact product hx hy lt nn (mul_nonneg (Nat.cast_nonneg _) nn)

end
end XuGap.FrozenLog
#print axioms XuGap.FrozenLog.successive
#print axioms XuGap.FrozenLog.base
#print axioms XuGap.FrozenLog.increment
#print axioms XuGap.FrozenLog.sequence_rate
