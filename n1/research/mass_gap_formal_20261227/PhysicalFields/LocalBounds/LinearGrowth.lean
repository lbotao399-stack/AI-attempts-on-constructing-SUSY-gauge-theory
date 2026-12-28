import LocalBounds.WeightGap
import LocalBounds.SmallProduct

/-!
# Linear combinations in a fixed energy order and a fixed diamond
-/
noncomputable section
open MeasureTheory Set Topology Filter
open scoped InnerProductSpace ENNReal ComplexConjugate
namespace XuGap
open Compose Spectral Asymptotics
open Continuum

set_option maxHeartbeats 1400000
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

variable {r e j' : ℝ} {x y : Spacetime} {U : D ≃ₗᵢ[ℂ] D}

local notation "OpH" => H →L[ℂ] H
variable {R M N : ℝ} {d d' : ℕ} {P Q : ℕ → Ops D} {A B : Ops D}

theorem Compose.add_growth (hA : cutGrowth s A M d) (hB : cutGrowth s B N d) :
    cutGrowth s (A+B) (M+N) d := by
  refine ⟨add_nonneg hA.1 hB.1,fun e he => ?_⟩
  rw [map_add,add_mul]
  exact (norm_add_le _ _).trans (add_le_add (hA.2 e he) (hB.2 e he))

theorem Compose.scale_growth (c : ℂ) (h : cutGrowth s A M d) :
    cutGrowth s (c • A) (‖c‖*M) d := by
  refine ⟨mul_nonneg (norm_nonneg _) h.1,fun e he => ?_⟩
  rw [map_smul,norm_smul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (h.2 e he) (norm_nonneg _)

omit [CompleteSpace H] in
theorem Compose.add_boost (a : wordBoost T n j P) (b : wordBoost T n j Q) :
    wordBoost T n j (fun i => P i + Q i) := by
  intro e he u v x y hx hy
  have h := (a e he u v x y hx hy).add (b e he u v x y hx hy)
  rw [zero_add] at h
  refine h.congr fun i => ?_
  change _ = ⟪u,(P i).act v + (Q i).act v⟫_ℂ -
    packetWeight j e * ⟪x,(P i).act y + (Q i).act y⟫_ℂ
  rw [inner_add_right,inner_add_right]
  ring

omit [CompleteSpace H] in
theorem Compose.scale_boost (a : wordBoost T n j P) (z : ℂ) :
    wordBoost T n j (fun i => z • P i) := by
  intro e he u v x y hx hy
  have h := (a e he u v x y hx hy).const_mul z
  rw [mul_zero] at h
  refine h.congr fun i => ?_
  change _ = ⟪u,z • (P i).act v⟫_ℂ - packetWeight j e * ⟪x,z • (P i).act y⟫_ℂ
  rw [inner_smul_right,inner_smul_right]
  ring

omit [CompleteSpace H] in
theorem Compose.shift_boost (a : wordBoost T n j P) (k : ℕ) :
    wordBoost T n j (fun i => P (k+i)) := by
  intro e he u v x y hx hy
  exact (a e he u v x y hx hy).comp
    (show Tendsto (fun i : ℕ => k+i) atTop atTop from
      by simpa only [add_comm] using tendsto_add_atTop_nat k)

#print axioms XuGap.Compose.add_growth
#print axioms XuGap.Compose.scale_growth
#print axioms XuGap.Compose.add_boost
#print axioms XuGap.Compose.scale_boost
#print axioms XuGap.Compose.shift_boost
end XuGap
