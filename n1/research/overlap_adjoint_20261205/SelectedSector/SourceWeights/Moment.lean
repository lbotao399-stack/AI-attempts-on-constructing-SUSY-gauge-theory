import SourceWeights.PathRate
import GroupedPaths.LengthMoments

/-! A fixed reduction of the exponential rate covers the entire polynomial through the stipulated order, including the empty path. -/
namespace XuGap.SourceWeights
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1GaugeAdmissionU01
open ActualNativeSignedRootedPredictor851 ActualNativeLocalGapRow851
open ActualNativeFaceSelectorBall851 hiding Site
open ActualStoredFaceSelectorPrice851 (anchor)
open LocalRows (tau Jet)
open PatchGap (rot adj coord)
open TreeSlice (travel)
open FrozenLog (angular)
open Filter Topology
open scoped Matrix.Norms.Operator ContDiff
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N P : ℕ} {x : E} {t D A B W α ρ : ℝ} {f g : E → ℝ}
    {m n l : ℕ} [NeZero m] [NeZero n] [NeZero l] {u v : E → SU2}
    {U : E → Config n} {z : Site n} {p : List Step}

variable (ht : 0 ≤ t) (lt : t ≤ 1) (hd : 0 ≤ D)

open WindowJets (marked)
open WickJets (priced)

def moment (ρ : ℝ) (j : ℕ) := (j.factorial:ℝ) / ρ^j * Real.exp ρ

theorem moment_nn (hρ : 0 < ρ) (j : ℕ) : 0 ≤ moment ρ j := by unfold moment; positivity

theorem absorb (hρ : 0 < ρ) {r : ℝ} (hr : 0 ≤ r) (j : ℕ) :
    (1+r)^j ≤ moment ρ j * Real.exp (ρ*r) := by
  have k := GroupedPaths.length_moment hρ (add_nonneg zero_le_one hr) j
  rw [zero_mul,Real.exp_zero,mul_one,sub_zero,mul_add,mul_one,Real.exp_add,← mul_assoc] at k
  exact k

include hd in
theorem power {a : ℝ} (ha : 1 ≤ a) {k : ℕ} (hi : k ≤ N) (hb : 0 ≤ B) :
    (D*a)^k * B ≤ D^k * (a^N*B) := by
  rw [mul_pow,mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ ha hi) hb) (pow_nonneg hd _)

include hd in
theorem shift {a : ℝ} (ha : 1 ≤ a) (p : priced N x (D*a) B f) :
    priced N x D (a^N*B) f :=
  ⟨p.1,fun i hi => (p.2 i hi).trans
    (power hd ha hi ((norm_nonneg _).trans (WindowJets.cost p)))⟩

include ht hd in
theorem change_rate {a : ℝ} (ha : 1 ≤ a) (p : marked N x t (D*a) B f) :
    marked N x t D (a^N*B) f := by
  refine ⟨shift hd ha p.plain,fun i lo hi => (p.active i lo hi).trans ?_⟩
  rw [mul_left_comm t]
  exact power hd ha hi (mul_nonneg ht p.nn)

end
end XuGap.SourceWeights
#print axioms XuGap.SourceWeights.moment
#print axioms XuGap.SourceWeights.moment_nn
#print axioms XuGap.SourceWeights.absorb
#print axioms XuGap.SourceWeights.power
#print axioms XuGap.SourceWeights.shift
#print axioms XuGap.SourceWeights.change_rate
