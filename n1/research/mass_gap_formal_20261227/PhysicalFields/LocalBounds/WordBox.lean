import LocalBounds.WordColumns
import LocalBounds.OddDivided
import LocalBounds.BracketBounds

/-!
# The operator bound on a limiting odd polynomial

The columns pass through a time average at unit energy and the two
actual boost compressions. The bound is uniform in the energy and the
transfer radius, using one spatial frame.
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

theorem Compose.word_unit_box (B : Boosts S) (action : ∀ x, m.U x = S.U (-x))
    (loc : F.Local g pos t) (h : wholeBounds s P M N)
    (hp : ∀ i, LinePoly F g pos (diamond 0 R) true (P i)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ A, spatialAxes A → ∀ d : Fin 3 → ℝ, (∀ i, 0 < d i) →
      ∀ p, ‖boxRead m 1 A ((limitPoint m h).block 1) spatialKernel d p‖ ≤
        C * Real.sqrt (d 0 * d 1 * d 2) := by
  let Q := limitPoint m h
  let U := lineOperator g pos Q (timeBump outerTime) 0
  let r := R+outerTime.rOut
  refine ⟨boxCost s (e:=1) zero_le_one U r spatialKernel,?_,?_⟩
  · unfold boxCost oddConstant
    positivity
  intro A hA d hd p
  let V := rightBand m zero_le_one (r+r) A U
    (fun _ _ sep => word_columns g pos loc hA hp h zero_le_one sep)
  refine V.remove (spatial_word_cont m 1 A (Q.block 1))
    (fun x => (m.tr 1).bound (Q.block 1) (A x)) (s.P 1) (s.cut.contract 1 zero_le_one)
    (B.flow zero_le_one) (reverseFlow (B.flow zero_le_one)) outerTime
    (by norm_num [outerTime]) ?_ spatialKernel hd p
  intro x
  change s.compress zero_le_one (translateOp m (A x) (lineOperator g pos Q (timeBump outerTime) 0)) = _
  rw [shift_line,zero_add]
  exact point_both_flow g pos B action zero_lt_one Q outerTime _

include unit mul strong motion in
theorem Compose.word_boost_box (loc : F.Local g pos t) (h : wholeBounds s P M N)
    (hp : ∀ i, LinePoly F g pos (diamond 0 R) true (P i))
    (hn : ‖n‖ = 1) (wt : spinWeight T n j (limitPoint m h)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ e ∈ Ioc (0:ℝ) 1, ∀ A, spatialAxes A →
      ∀ d : Fin 3 → ℝ, (∀ i, 0 < d i) → ∀ p,
      ‖boxRead m e (boostPlane n e A) ((limitPoint m h).block e) spatialKernel d p‖ ≤
        ‖packetWeight j e‖ * (C * Real.sqrt (d 0 * d 1 * d 2)) := by
  obtain ⟨X,ms,η,S,action⟩ := translation_model g pos
  let B := spinBoosts action T unit mul strong motion
  obtain ⟨C,hC,b⟩ := word_unit_box g pos B action loc h hp
  refine ⟨C,hC,fun e he A hA d hd p => ?_⟩
  rw [boost_box_weight g T unit mul strong motion S action hn wt he A hd p,norm_smul]
  exact mul_le_mul_of_nonneg_left ((both_sides_bound (low_boost_bound s _ he.1) _).trans
    (b A hA d hd p)) (norm_nonneg _)

include unit mul strong motion in
theorem Compose.word_divided (loc : F.Local g pos t) (h : wholeBounds s P M N)
    (hp : ∀ i, LinePoly F g pos (diamond 0 R) true (P i))
    (hn : ‖n‖ = 1) (wt : spinWeight T n j (limitPoint m h))
    (hv : v ≠ 0) (hw : ‖w‖ ≤ 1) (f : CompactTransfer) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ e ∈ Ioc (0:ℝ) 1, ∀ ρ : ℝ, 0 < ρ →
      ‖operatorTest m e (undo hv w (atScale f e ρ)) (wordValue s P e)‖ ≤
        K * (‖packetWeight j e‖ * e) * (ρ * Real.sqrt ρ) := by
  obtain ⟨A,C,hA,hC,hf⟩ := divided_boxes hv hw f hn
  obtain ⟨D₁,hD₁,bd⟩ := word_boost_box g pos T unit mul strong motion loc h hp hn wt
  have hk := kernel_nonneg f
  have hu := kernel_nonneg (rootMultiplier hv w)
  refine ⟨kernelNorm f * kernelNorm (rootMultiplier hv w) * D₁ * (C * Real.sqrt C),
    by positivity,?_⟩
  intro e he ρ hρ
  have hd := boost_widths_pos he.1 (mul_pos hC hρ)
  rw [wordValue,limit_point_value m h he.1]
  refine (covered_test m e _ hd (hf e he ρ hρ)).trans ?_
  refine (mul_le_mul (undo_cost hv hw f e ρ) (bd e he A hA _ hd 0)
    (norm_nonneg _) (mul_nonneg hk hu)).trans_eq ?_
  have vol := boost_volume he.1 hC hρ
  dsimp only at vol
  rw [vol]
  ring

#print axioms XuGap.Compose.word_unit_box
#print axioms XuGap.Compose.word_boost_box
#print axioms XuGap.Compose.word_divided
end XuGap
