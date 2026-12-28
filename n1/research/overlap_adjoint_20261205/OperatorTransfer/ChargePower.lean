import SmearPowers

/-!
# One charge raises the power by one half

The translated test, cut and action always concern the same
operator. The estimates use both band preservation statements.
-/
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
namespace EnergyUnits
open Continuum

set_option maxHeartbeats 1150000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 5200

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Sector D} {m : Motion s}
    {r c e : ℝ}
local notation "OpH" => H →L[ℂ] H

open Compose UniformGradient Asymptotics
local notation "lo" => 𝓝[>] (0:ℝ)
local notation "EndD" => Module.End ℂ D
local notation "Smears" => hookTests.compact → EndD
variable {Λ : Type*} {P : PointFamily m Λ} {a : Λ} {g : Generators m}
    {φ : Grading s} {p : ℝ} {v : ℂ} {z : Z}

omit [CompleteSpace H] in
theorem act_power {B : ℝ → OpH} {R : ∀ e : ℝ, 0 < e → OpH}
    (hr : ∀ e, ∀ he : 0 < e, ‖R e he‖ ≤ 2*√e)
    (h : B =O[lo] (fun E : ℝ => E^p)) (b : Bool) :
    (fun e => if he : 0 < e then bandAct (R e he) b (B e) else 0) =O[lo]
      (fun E : ℝ => E^(p + 1/2)) := by
  obtain ⟨C,hC⟩ := h.bound
  refine IsBigO.of_bound (4*C) ?_
  filter_upwards [hC,self_mem_nhdsWithin] with e hc (he : 0 < e)
  rw [dif_pos he,Real.norm_of_nonneg (by positivity),Real.rpow_add he,← Real.sqrt_eq_rpow]
  rw [Real.norm_of_nonneg (by positivity)] at hc
  refine (rotated_norm _ _ _).trans ?_
  calc
    _ ≤ 2*(2*√e)*‖B e‖ := by gcongr; exact hr _ _
    _ ≤ 2*(2*√e)*(C*e^p) := mul_le_mul_of_nonneg_left hc (by positivity)
    _ = _ := by ring

theorem rotated_power {X : Smears} (h : X ∈ smearPowers s p)
    (Q : Ops D) (R : ∀ e : ℝ, 0 < e → OpH)
    (hr : ∀ e, ∀ he : 0 < e, ‖R e he‖ ≤ 2*√e)
    (b : Bool) (cut : ∀ e, ∀ he : 0 < e, ∀ A : Ops D,
      cutAt s e (rotatedAction Q b A) = bandAct (R e he) b (cutAt s e A)) :
    (fun f => rotatedAction Q.act b (X f)) ∈ smearPowers s (p + 1/2) := by
  obtain ⟨A,B,Y,ha,hb,ht,hy⟩ := h
  refine ⟨_,_,_,?_,lift_rotated hb Q b,?_,act_power hr hy b⟩
  · intro f
    dsimp only
    rw [← ha f]
    cases b <;> rfl
  · intro e he
    simp only [cut _ he,dif_pos he]
    exact ((bandAct (R e he) b).continuous.tendsto _).comp (ht e he)

theorem q_power (q : Charges g φ) {X : Smears} (h : X ∈ smearPowers s p)
    (i : Fin 2) (b : Bool) :
    (fun f => q.physical.undotted i b (X f)) ∈ smearPowers s (p + 1/2) := by
  apply rotated_power h (q.Q i) (fun _ he => q.physical.cutQ q.cut he.le i)
    (fun _ he => (q.physical.op_norm q.cut he.le i).1) b
  intro e he A
  apply cut_rotated he
  · intro x
    exact Subtype.ext (q.physical.preserve q.cut he.le (q.cut.core_fixed he.le x) i).1
  · intro x
    rw [ContinuousLinearMap.star_eq_adjoint,q.physical.cut_adjoint]
    exact Subtype.ext (q.physical.preserve q.cut he.le (q.cut.core_fixed he.le x) i).2

#print axioms XuGap.EnergyUnits.act_power
#print axioms XuGap.EnergyUnits.rotated_power
#print axioms XuGap.EnergyUnits.q_power
end EnergyUnits
end XuGap
