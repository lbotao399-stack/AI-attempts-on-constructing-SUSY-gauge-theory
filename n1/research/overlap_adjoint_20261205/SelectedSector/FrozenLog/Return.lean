import FrozenLog.Product

/-! Adjunction in the Hilbert norm has unit cost for negative visits. Convert back to maximum row sum at the end of each word. -/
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

section
open scoped Matrix.Norms.L2Operator

theorem inverse (h : angular N x t D U) : angular N x t D (fun y => (U y)⁻¹) := by
  simp only [angular,fund_inv]
  have w := transfer h (starL ℝ (A := Mat2)).toContinuousLinearMap
    (le_refl (1:ℝ)) (fun y => by rw [one_mul]; exact (norm_star y).le)
  rw [one_mul] at w
  exact w

theorem faster (h : angular N x t D U) (ht : 0 ≤ t) (hd : 0 ≤ D) (b : D ≤ B) :
    angular N x t B U :=
  ⟨h.1,fun i lo hi => (h.2 i lo hi).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd b _) ht)⟩

end

open scoped Matrix.Norms.Operator

theorem convert_back (M : Mat2) : ‖M‖ ≤ 2*AxialCopies.norm₂ M := by
  let r : NNReal := ⟨2*AxialCopies.norm₂ M,mul_nonneg (by norm_num) (AxialCopies.norm₂_nn _)⟩
  rw [Matrix.linfty_opNorm_def]
  change _ ≤ (r:ℝ)
  refine NNReal.coe_le_coe.mpr (Finset.sup_le fun i _ => NNReal.coe_le_coe.mp ?_)
  rw [NNReal.coe_sum,Fin.sum_univ_two,coe_nnnorm,coe_nnnorm]
  change _ ≤ 2*AxialCopies.norm₂ M
  rw [two_mul]
  exact add_le_add (matrixEntryL2Bound M i 0) (matrixEntryL2Bound M i 1)

theorem from_angular (h : angular N x t D U) :
    speed N x t (2*D) (fun y => fundamental (U y)) :=
  @transfer N E _ _ t D 2 x Mat2 Mat2 hilbert hilbertSpace _ _
    (fun y => fundamental (U y)) h (ContinuousLinearMap.id ℝ Mat2) (by norm_num)
    convert_back

end
end XuGap.FrozenLog
#print axioms XuGap.FrozenLog.inverse
#print axioms XuGap.FrozenLog.faster
#print axioms XuGap.FrozenLog.convert_back
#print axioms XuGap.FrozenLog.from_angular
