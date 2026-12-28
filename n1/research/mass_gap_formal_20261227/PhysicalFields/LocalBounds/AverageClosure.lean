import LocalBounds.PairClosure

/-!
Both vacuum columns are averaged with one real time kernel. This is
needed to keep the adjoint column in the same closed real subspace.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate SchwartzMap ContDiff ENat
namespace XuGap
open Compose
open Continuum
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 155000
set_option maxRecDepth 4500

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Sector D} {m : Motion s} {e : ℝ}
    {g : Generators m} {S Λ : Type*} [AddCommGroup S] [Module ℝ S] {t : Tests S}
    {F : PointFamily m Λ} {w : Momentum} {r : ℝ}
    {n : ℕ} {M : ℝ} {W : ℕ → Ops D}
local notation "OpH" => H →L[ℂ] H

variable (g : Generators m) (pos : ∀ u : D, 0 ≤ (⟪u,s.energy u⟫_ℂ).re)

variable {O O' : Set Spacetime} {p p' : Bool} {A B : Ops D}


theorem Compose.pair_averaged (h : wholeBounds s W M n) (b : ContDiffBump (0:ℝ))
    (L : H × H →L[ℝ] H × H)
    (hw : ∀ j, ∀ t : ℝ, |t| ≤ b.rOut →
      L (movePair m (t • basis 0) (vacPair s (W j))) ∈ polyPairs g pos F O) :
    L (localColumn g pos (limitPoint m h) b,localColumn g pos (oppositePoint (limitPoint m h)) b)
      ∈ pairClosure g pos F O := by
  rw [← point_pair]
  apply (pair_closed g pos F O).mem_of_tendsto
    ((L.continuous.tendsto _).comp (word_vacuum g pos h (timeBump b)))
  filter_upwards with j
  have hi := move_pair_integrable m (timeBump b) (vacPair s (W j))
  rw [Function.comp_apply,word_average,← L.integral_comp_comm hi]
  apply real_integral _ (pair_closed g pos F O) (L.integrable_comp hi)
  intro u
  change L ((b.normed volume u : ℂ) • movePair m _ _) ∈ _
  rw [Complex.coe_smul,map_smul]
  by_cases hu : b.normed volume u = 0
  · rw [hu,zero_smul]
    exact Submodule.zero_mem _
  have hs : u ∈ Function.support (b.normed volume) := hu
  rw [b.support_normed_eq,Metric.mem_ball,dist_zero_right,Real.norm_eq_abs] at hs
  exact Submodule.smul_mem _ _ (subset_closure (hw j u hs.le))

#print axioms XuGap.Compose.pair_averaged
end XuGap
