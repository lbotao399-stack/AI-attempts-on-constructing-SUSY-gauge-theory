import ScalarPower

/-!
# Low-energy powers for compact field identities

A power is witnessed on the full exterior block, using the
shrinking time tests at fixed energy. Compact test identities
therefore transfer it without multiplying any unbounded limits.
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

def realizesPower (s : Sector D) (p : ℝ) (X : Smears) : Prop :=
  ∃ (A : hookTests.compact → Ops D) (B : Spacetime → TimeTest → Ops D) (Y : ℝ → OpH),
    (∀ f, (A f).act = X f) ∧ lineLift hookTests A B ∧
    (∀ e, 0 < e → Tendsto (fun j => cutAt s e (B 0 (siteTest j))) atTop (𝓝 (Y e))) ∧
    Y =O[lo] (fun E : ℝ => E^p)

def smearPowers (s : Sector D) (p : ℝ) : Submodule ℂ (Smears) where
  carrier := {X | realizesPower s p X}
  zero_mem' := by
    refine ⟨0,0,0,fun _ => rfl,?_,?_,?_⟩
    · intro u v
      refine ⟨0,continuous_const,?_,?_⟩
      · intro h
        simp only [Pi.zero_apply,mul_zero,integrable_zero,integral_zero,true_and]
        exact inner_zero_right _
      · intro x f
        simp only [Pi.zero_apply,mul_zero,integrable_zero,integral_zero,true_and]
        exact inner_zero_right _
    · intro e _
      simp only [Pi.zero_apply,map_zero]
      exact tendsto_const_nhds
    · exact isBigO_zero _ _
  add_mem' := by
    rintro X Y ⟨A,B,U,a,b,h,c⟩ ⟨L,K,V,l,k,j,d⟩
    refine ⟨fun f => A f + L f,fun x f => B x f + K x f,U+V,?_,lift_add b k,?_,c.add d⟩
    · intro f
      exact congrArg₂ (· + ·) (a f) (l f)
    · intro e he
      simp only [map_add]
      exact (h e he).add (j e he)
  smul_mem' := by
    rintro z X ⟨A,B,U,a,b,h,c⟩
    refine ⟨fun f => z • A f,fun x f => z • B x f,z • U,?_,lift_smul b z,?_,c.const_smul_left z⟩
    · intro f
      exact congrArg (fun T => z • T) (a f)
    · intro e he
      simp only [map_smul]
      exact (h e he).const_smul z

theorem power_of_point (g : Generators m) (pos : ∀ x : D, 0 ≤ (⟪x,s.energy x⟫_ℂ).re)
    {X : Smears} (eq : ∀ f, (P.read g pos hookTests a f).act = X f)
    (h : (P.point a).block =O[lo] (fun E : ℝ => E^p)) : X ∈ smearPowers s p :=
  ⟨P.read g pos hookTests a,fun x f => lineOperator g pos (P.point a) f x,
    (P.point a).block,eq,lift_point _ _ _ _ _,fun _ he => point_concentrate g pos he _,h⟩

theorem point_of_power (g : Generators m) (pos : ∀ x : D, 0 ≤ (⟪x,s.energy x⟫_ℂ).re)
    {X : Smears} (eq : ∀ f, (P.read g pos hookTests a f).act = X f)
    (h : X ∈ smearPowers s p) : (P.point a).block =O[lo] (fun E : ℝ => E^p) := by
  obtain ⟨A,B,Y,ha,hb,ht,hy⟩ := h
  have H₀ : Y =ᶠ[lo] (P.point a).block := by
    filter_upwards [self_mem_nhdsWithin] with e (he : 0 < e)
    apply tendsto_nhds_unique (ht e he)
    refine (point_concentrate g pos he (P.point a)).congr fun j => ?_
    exact congrArg (cutAt s e)
      (lift_eq (lift_point g pos hookTests P a) hb
        (fun f => Subtype.ext ((eq f).trans (ha f).symm)) 0 (siteTest j))
  exact hy.congr' H₀ EventuallyEq.rfl

#print axioms XuGap.EnergyUnits.power_of_point
#print axioms XuGap.EnergyUnits.point_of_power
end EnergyUnits
end XuGap
