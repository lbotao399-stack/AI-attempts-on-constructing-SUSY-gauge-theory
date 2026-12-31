import FrozenLog.Array
import AxialCopies.Norm

/-! Convert the derivative norm once at each end of the entire transporter. The two operator norms have the same underlying real vector space. -/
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

theorem transfer {F G : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {f : E → F}
    (v : speed N x t D f)
    (L : F →L[ℝ] G) (h : 1 ≤ B) (b : ∀ y, ‖L y‖ ≤ B * ‖y‖) :
    speed N x t (B*D) (L ∘ f) := by
  refine ⟨L.contDiff.comp v.1,fun i lo hi => ?_⟩
  have m : (i : WithTop ℕ∞) ≤ N := by exact_mod_cast hi
  rw [L.iteratedFDeriv_comp_left v.1.contDiffAt m,mul_pow]
  refine (L.norm_compContinuousMultilinearMap_le _).trans ?_
  have a : ‖L‖ ≤ B^i := (L.opNorm_le_bound (zero_le_one.trans h) b).trans (le_self_pow₀ h (by omega))
  exact (mul_le_mul a (v.2 i lo hi) (norm_nonneg _) ((norm_nonneg _).trans a)).trans_eq
    (by ring)

section
open scoped Matrix.Norms.L2Operator

def angular (N : ℕ) (x : E) (t D : ℝ) (U : E → SU2) :=
  speed N x t D (fun w => fundamental (U w))

abbrev hilbert := (inferInstance : NormedAddCommGroup Mat2)
abbrev hilbertSpace := (inferInstance : NormedSpace ℝ Mat2)

theorem stationary (N : ℕ) (x : E) (U : SU2) (ht : 0 ≤ t) :
    angular N x t 0 (fun _ => U) := static x _ ht le_rfl

end

open scoped Matrix.Norms.Operator

def up := max 1 AxialCopies.conversion

theorem up_le : 1 ≤ up := le_max_left _ _

theorem to_angular
    (h : speed N x t D (fun y => fundamental (U y))) :
    angular N x t (up*D) U := by
  refine @transfer N E _ _ t D up x Mat2 Mat2 _ _ hilbert hilbertSpace
    (fun y => fundamental (U y)) h (ContinuousLinearMap.id ℝ Mat2) up_le ?_
  exact fun y => (AxialCopies.convert_norm y).trans (mul_le_mul_of_nonneg_right
    (le_max_right 1 _) (norm_nonneg _))

end
end XuGap.FrozenLog
#print axioms XuGap.FrozenLog.transfer
#print axioms XuGap.FrozenLog.angular
#print axioms XuGap.FrozenLog.hilbert
#print axioms XuGap.FrozenLog.hilbertSpace
#print axioms XuGap.FrozenLog.stationary
#print axioms XuGap.FrozenLog.up
#print axioms XuGap.FrozenLog.up_le
#print axioms XuGap.FrozenLog.to_angular
