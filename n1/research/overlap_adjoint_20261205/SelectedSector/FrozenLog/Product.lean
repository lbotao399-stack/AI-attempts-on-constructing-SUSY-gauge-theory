import FrozenLog.Transfer

/-! In the Hilbert operator norm every undifferentiated group factor costs exactly one. The full binomial sum adds the speeds, even for repeated visits to the same link. -/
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

open scoped Matrix.Norms.L2Operator

theorem plain (h : angular N x t D U) (lt : t ≤ 1) (hd : 0 ≤ D) (k : ℕ) (hi : k ≤ N) :
    ‖iteratedFDeriv ℝ k (fun y => fundamental (U y)) x‖ ≤ D^k := by
  by_cases e : k = 0
  · rw [e,norm_iteratedFDeriv_zero,fund_norm_one,pow_zero]
  exact (h.2 k (by omega) hi).trans (mul_le_of_le_one_left (pow_nonneg hd _) lt)

theorem product (h : angular N x t D U) (g : angular N x t B V)
    (lt : t ≤ 1) (hd : 0 ≤ D) (hb : 0 ≤ B) :
    angular N x t (D+B) (fun y => U y * V y) := by
  simp only [angular,fund_mul]
  refine ⟨h.1.mul g.1,fun k lo hi => ?_⟩
  have top : (k : WithTop ℕ∞) ≤ N := by exact_mod_cast hi
  refine (norm_iteratedFDeriv_mul_le h.1 g.1 x top).trans ?_
  rw [add_pow,Finset.mul_sum]
  refine Finset.sum_le_sum fun i j => ?_
  have hi' := Nat.le_of_lt_succ (Finset.mem_range.mp j)
  by_cases e : i = 0
  · have a := plain h lt hd i (hi'.trans hi)
    have b := g.2 (k-i) (by omega) (by omega)
    exact (mul_le_mul (mul_le_mul_of_nonneg_left a (Nat.cast_nonneg (k.choose i))) b
      (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) ((norm_nonneg _).trans a))).trans_eq (by ring)
  have a := h.2 i (by omega) (hi'.trans hi)
  have b := plain g lt hb (k-i) (by omega)
  exact (mul_le_mul (mul_le_mul_of_nonneg_left a (Nat.cast_nonneg (k.choose i))) b
    (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) ((norm_nonneg _).trans a))).trans_eq (by ring)

end
end XuGap.FrozenLog
#print axioms XuGap.FrozenLog.plain
#print axioms XuGap.FrozenLog.product
