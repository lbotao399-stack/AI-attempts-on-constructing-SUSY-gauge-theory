import LocalBounds.LimitCost
import LocalBounds.ScaleBumps
import LocalBounds.WordBox

/-!
# Uniform box estimate on both actual limiting columns

The constant is explicit, independent of the sector and its spectrum.
-/
noncomputable section
open MeasureTheory Set Topology Filter
open scoped InnerProductSpace ENNReal ComplexConjugate
namespace XuGap
open Compose Spectral Asymptotics
open Continuum

set_option maxHeartbeats 820000
set_option synthInstance.maxHeartbeats 135000
set_option maxRecDepth 4300

attribute [local instance] spinTopology spinSpace spinT2 spinCompact
  spinCountable spinContinuous spinBorel spinMeasMul
attribute [local instance] rotation_compact rotationSpace rotationBorel rotationMeasMul

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Sector D} {m : Motion s}

variable {Λ W : Type*} [AddCommGroup W] [Module ℝ W] {t : Continuum.Tests W}
    {F : Continuum.PointFamily m Λ} {b : ContDiffBump (0:ℝ)} {a c : Λ}
    (g : Generators m) (pos : ∀ v : D, 0 ≤ (⟪v,s.energy v⟫_ℂ).re)

local notation "lo" => 𝓝[>] (0:ℝ)

variable (T : SL2 → H ≃ₗᵢ[ℂ] H)
    (unit : ∀ v, T 1 v = v) (mul : ∀ h k v, T (h*k) v = T h (T k v))
    (strong : ∀ v, Continuous (fun h => T h v))
    (motion : ∀ h x v, m.U x (T h v) = T h (m.U (spinTest h x) v))
    {n : Spatial} {j : ℝ} {L : Finset UniformGradient.Chart} {v : ℂ}

open UniformGradient
variable {P : ℕ → Ops D} {M R : ℝ} {N : ℕ} {w : Momentum}
variable {X : Type*} [MeasurableSpace X] {η : Measure X} {S : Model H η}

include g pos in
theorem Compose.local_box (B : Boosts S) (action : ∀ x, m.U x = S.U (-x))
    (h : wholeBounds s P M N)
    (hp : ∀ i, ∀ x y : Spacetime, Apart (diamond x R) (diamond y R) →
      translateOp m x (P i).dagger * translateOp m y (P i) =
        gradePhase true true • (translateOp m y (P i) * translateOp m x (P i).dagger)) :
    ∀ A, spatialAxes A → ∀ d : Fin 3 → ℝ, (∀ i, 0 < d i) →
      ∀ p, ‖boxRead m 1 A ((limitPoint m h).block 1) spatialKernel d p‖ ≤
        unitBoxCost N M (R+outerTime.rOut) outerTime spatialKernel * Real.sqrt (d 0 * d 1 * d 2) := by
  let Q := limitPoint m h
  let U := lineOperator g pos Q (timeBump outerTime) 0
  let r := R+outerTime.rOut
  intro A hA d hd p
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (word_box_cost g pos h outerTime r spatialKernel) (Real.sqrt_nonneg _))
  let V := rightBand m zero_le_one (r+r) A U
    (fun _ _ sep => local_columns g pos hA hp h zero_le_one sep)
  refine V.remove (spatial_word_cont m 1 A (Q.block 1))
    (fun x => (m.tr 1).bound (Q.block 1) (A x)) (s.P 1) (s.cut.contract 1 zero_le_one)
    (B.flow zero_le_one) (reverseFlow (B.flow zero_le_one)) outerTime
    (by norm_num [outerTime]) ?_ spatialKernel hd p
  intro x
  change s.compress zero_le_one (translateOp m (A x) (lineOperator g pos Q (timeBump outerTime) 0)) = _
  rw [shift_line,zero_add]
  exact point_both_flow g pos B action zero_lt_one Q outerTime _

include g pos unit mul strong motion in
theorem Compose.local_boost_box (h : wholeBounds s P M N)
    (hp : ∀ i, ∀ x y : Spacetime, Apart (diamond x R) (diamond y R) →
      translateOp m x (P i).dagger * translateOp m y (P i) =
        gradePhase true true • (translateOp m y (P i) * translateOp m x (P i).dagger))
    (hn : ‖n‖ = 1) (wt : spinWeight T n j (limitPoint m h)) :
    ∀ e ∈ Ioc (0:ℝ) 1, ∀ A, spatialAxes A →
      ∀ d : Fin 3 → ℝ, (∀ i, 0 < d i) → ∀ p,
      ‖boxRead m e (boostPlane n e A) ((limitPoint m h).block e) spatialKernel d p‖ ≤
        ‖packetWeight j e‖ * (unitBoxCost N M (R+outerTime.rOut) outerTime spatialKernel * Real.sqrt (d 0 * d 1 * d 2)) := by
  obtain ⟨X,ms,η,S,action⟩ := translation_model g pos
  let B := spinBoosts action T unit mul strong motion
  have b := local_box g pos B action h hp
  intro e he A hA d hd p
  rw [boost_box_weight g T unit mul strong motion S action hn wt he A hd p,norm_smul]
  exact mul_le_mul_of_nonneg_left ((both_sides_bound (low_boost_bound s _ he.1) _).trans
    (b A hA d hd p)) (norm_nonneg _)


include motion in
theorem Compose.scale_motion {r : ℝ} (hr : 0 < r) (h : SL2) (x : Spacetime) (v : H) :
    (unitMotion m hr).U x (T h v) = T h ((unitMotion m hr).U (spinTest h x) v) := by
  change m.U (r • x) (T h v) = T h (m.U (r • spinTest h x) v)
  rw [motion,map_smul]

#print axioms XuGap.Compose.local_box
#print axioms XuGap.Compose.local_boost_box
#print axioms XuGap.Compose.scale_motion
end XuGap
