import LocalBounds.TensorCut

/-!
# Retain the actual left-scalar summands in the dotted-frame splitting

The unrestricted Casimir eigenspace may contain other representations.
The only tensor identifications below concern the components of the
particular source used in this same dotted frame.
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

theorem Compose.dotted_parts (d : DottedFrame S z Q) (v : Y) :
    ∃ I : Finset ℕ, d.higher v = ∑ k ∈ I, d.act (S.component k v) ∧
      ∀ k ∈ I, S.casimir (d.act (S.component k v)) =
        (((k:ℂ)+3/2)*((k:ℂ)+5/2)) • d.act (S.component k v) := by
  obtain ⟨I,h⟩ := S.finite v
  refine ⟨I,?_,?_⟩
  · rw [DottedFrame.higher,DottedFrame.Y,h,map_add,d.column,map_sum,add_sub_cancel_left]
  · intro k _
    rw [d.commute,S.large,map_smul]

theorem Compose.higher_tensor (hz : direction z 0 = 1) (d : DottedFrame S z Q)
    (v : Y) (read : ℝ → Y →ₗ[ℂ] OpH)
    (raw : ∀ k, d.act (S.component k v) ≠ 0 →
      tensorCut T F k (fun e => read e (d.act (S.component k v)))) :
    highComponents T F (fun e => read e (d.higher v)) := by
  obtain ⟨I,eq,_⟩ := dotted_parts d v
  rw [eq]
  refine tensor_cut_sum T hz read (fun k => d.act (S.component k v)) ?_ I
  intro k
  by_cases h : d.act (S.component k v) = 0
  · refine ⟨0,Fin.elim0,Fin.elim0,fun i => Fin.elim0 i,?_⟩
    exact Eventually.of_forall fun e he u v' => by simp [h]
  exact raw k h

#print axioms XuGap.Compose.dotted_parts
#print axioms XuGap.Compose.higher_tensor
end XuGap
