import LocalBounds.TensorSpan

/-!
# Finite sums of tensor components evaluated on the original energy cuts

Only the chosen left-scalar sector is used. On this sector the index k
of the actual dotted component selects degree 2k+3.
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

open UniformGradient
local notation "OpH" => H →L[ℂ] H
variable {k h : ℕ} {X : ℝ → H →L[ℂ] H} {z z₀ : UniformGradient.Z}
variable {Y : Type*} [AddCommGroup Y] [Module ℂ Y]
  {S : DottedSpin Y UniformGradient.Z} {Q : Module.End ℂ Y}

def Compose.tensorCut (T : SL2 → H ≃ₗᵢ[ℂ] H) (F : PointFamily m Λ) (k : ℕ)
    (X : ℝ → OpH) : Prop :=
  ∃ (r : ℕ) (A : Fin r → dottedTensor D (2*k+3))
    (w : Fin r → Fin (2*k+3) → UniformGradient.Z),
    (∀ i, physicalTensor T F (A i)) ∧
    ∀ᶠ e in lo, ∀ he : 0 < e, ∀ u v : H, ⟪u,X e v⟫_ℂ =
      ∑ i, A i (w i) (s.cut.core he.le u) (s.cut.core he.le v)

theorem Compose.tensor_cut_form (hz₀ : direction z₀ 0 = 1) (h : tensorCut T F k X) :
    ∃ B ∈ highSpace T F, ∀ᶠ e in lo, ∀ he : 0 < e, ∀ u v : H, ⟪u,X e v⟫_ℂ =
      B (s.cut.core he.le u) (s.cut.core he.le v) := by
  obtain ⟨r,A,w,ha,eq⟩ := h
  refine ⟨∑ i, A i (w i),(highSpace T F).sum_mem fun i _ =>
    tensor_span T hz₀ _ (ha i) _,?_⟩
  filter_upwards [eq] with e he
  intro p u v
  simpa only [Finset.sum_apply] using he p u v

theorem Compose.tensor_cut_sum (hz₀ : direction z₀ 0 = 1)
    (read : ℝ → Y →ₗ[ℂ] OpH) (a : ℕ → Y)
    (h : ∀ k, tensorCut T F k (fun e => read e (a k))) (I : Finset ℕ) :
    highComponents T F (fun e => read e (∑ k ∈ I, a k)) := by
  choose B hb eq using fun k => tensor_cut_form T hz₀ (h k)
  refine high_space_read T (A:=∑ k ∈ I, B k) ((highSpace T F).sum_mem fun k _ => hb k) ?_
  have common : ∀ᶠ e in lo, ∀ k ∈ I, ∀ he : 0 < e, ∀ u v : H,
      ⟪u,read e (a k) v⟫_ℂ = B k (s.cut.core he.le u) (s.cut.core he.le v) :=
    (eventually_all_finset I).mpr fun k _ => eq k
  filter_upwards [common] with e he
  intro a' u v
  simp only [map_sum,ContinuousLinearMap.sum_apply,inner_sum,Finset.sum_apply]
  exact Finset.sum_congr rfl fun k hk => he k hk a' u v

#print axioms XuGap.Compose.tensor_cut_form
#print axioms XuGap.Compose.tensor_cut_sum
end XuGap
