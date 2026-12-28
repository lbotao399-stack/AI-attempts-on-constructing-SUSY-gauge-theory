import MixedDescent
import SixProducts

/-!
# Transverse contribution to the primitive

The offset costs no angular gain. Its derivative in the null
direction supplies the extra power of the shell parameter.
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


open Compose UniformGradient
variable {g : Generators m} {φ : Grading s} {z : Z} {v : ℂ} {I : Finset UniformGradient.Chart}
    {ρ u M R : ℝ} {d : ℕ} {W : ℕ → Ops D}


variable {Λ S : Type*} [AddCommGroup S] [Module ℝ S] {t : Tests S}
    {P : PointFamily m Λ} {q : Charges g P.grade} {ℓ : Fin 4 → Λ}
    {w : Momentum} {r₀ : ℝ}

open SpatialInsertion Asymptotics
local notation "lo" => 𝓝[>] (0:ℝ)

theorem odd_uniform (A : Point s) (h : A.block =O[lo] (fun E : ℝ => E^((5:ℝ)/2)))
    (m : Motion s) (hd : det z (perp z) = 1) (f : CompactTransfer) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ e, ∀ he : e ∈ Ioc (0:ℝ) 1, ∀ u, ∀ hu : u ∈ Ioc (0:ℝ) 1,
      ‖operatorTest m e (pullTest (zoom hd he.1 hu.1) f) (A.block e)‖ ≤
        C * (e^2 * √e) := by
  obtain ⟨M,hM⟩ := eventual_growth A (by norm_num) h
  have hf : 0 ≤ kernelNorm f := integral_nonneg fun _ => norm_nonneg _
  refine ⟨kernelNorm f * M,mul_nonneg hf hM.constant,fun e he u hu => ?_⟩
  have h₁ := hM.low e he.1 he.2
  rw [five_halves he.1] at h₁
  refine (test_cost m e _ _).trans ?_
  rw [pull_cost,mul_assoc]
  exact mul_le_mul_of_nonneg_left h₁ hf

theorem mixed_scalar {C A B : ℝ} (he : 0 < e) (hu : u ∈ Ioc (0:ℝ) 1)
    (hc : 0 ≤ C) (ha : 0 ≤ A) :
    2*√e * (C * (e^3 * √e) * u^6 +
      (e*u^4 * (A * (e^2 * √e) * u^6) + e*u^5 * (B * (e^2 * √e)))) ≤
      e*u^4 * (2*(C+A+B) * e^3 * u) := by
  have h₁ := mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one hu.1.le hu.2 (by norm_num : 5 ≤ 6)) hc
  have h₂ := mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one hu.1.le hu.2 (by norm_num : 5 ≤ 10)) ha
  calc
    _ = 2*(√e)^2*e^3*(C*u^6 + A*u^10 + B*u^5) := by ring
    _ ≤ 2*(√e)^2*e^3*(C*u^5 + A*u^5 + B*u^5) :=
      mul_le_mul_of_nonneg_left (add_le_add (add_le_add h₁ h₂) le_rfl) (by positivity)
    _ = _ := by rw [Real.sq_sqrt he.le]; ring

theorem mixed_patch (h : testRelations t P q ℓ z w) {hd : det z (perp z) = 1}
    (hw : w 0 = 0) (hp : ray z w = 0)
    (hpair : pairPatch q hd hd 2 (P.point (ℓ 3)).block)
    (hnull : oddPatch m hd 1 (P.point (ℓ 1)).block)
    (hoff : (P.point (ℓ 2)).block =O[lo] (fun E : ℝ => E^((5:ℝ)/2)))
    (f : CompactTransfer) :
    cubicPatch m hd (P.point (ℓ 3)).block (weightedTest f middle) := by
  obtain ⟨C,hC,hc⟩ := hpair f
  obtain ⟨A,hA,h₁⟩ := hnull (weightedTest f (offsetSlot z w))
  obtain ⟨B,_,h₂⟩ := odd_uniform _ hoff m hd (weightedTest f (slot 0))
  refine ⟨2*(C+A+B),fun e he u hu => ?_⟩
  let S₀ := rayAlgebra q.physical hd
  let S₁ := rayAlgebra q.physical (companion_det hd)
  have h₀ := he.1
  have h₃ := hu.1
  have hw₁ : 0 < e*u^4 := by positivity
  have a := (hc e he u hu).1
  have c := (mixed_descent h hd hw hp h₀ h₃ f).trans
    (add_le_add (mul_le_mul_of_nonneg_left (h₁ e he u hu) hw₁.le)
      (mul_le_mul_of_nonneg_left (h₂ e he u hu) (by positivity)))
  apply le_of_mul_le_mul_left _ hw₁
  refine (orders_at_width h₀ hw₁ (S₀.op_norm q.cut h₀.le 0).1
    (S₁.op_norm q.cut h₀.le 0).2 (mixed_momentum q hd h₀.le)
    (transverse_slot g hd h₀ h₃ f ((P.point (ℓ 3)).block e))).trans ?_
  exact (mul_le_mul_of_nonneg_left (add_le_add a c) (by positivity)).trans
    (mixed_scalar h₀ hu hC hA)

#print axioms XuGap.EnergyUnits.odd_uniform
#print axioms XuGap.EnergyUnits.mixed_scalar
#print axioms XuGap.EnergyUnits.mixed_patch
end EnergyUnits
end XuGap
